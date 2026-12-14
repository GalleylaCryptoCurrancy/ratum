/-
  Ratum.Core.Cpi — Minimal `sol_invoke_signed_c` wrapper for Ratum CPIs.
-/
import LeanSVM
import Ratum.Core.Errors
import Ratum.Core.Account

open LeanSVM
open LeanSVM.CPI

namespace Ratum.Core

abbrev CpiList := Ptr

abbrev MAX_CPI_ACCOUNTS : UInt64 := 8
abbrev MAX_CPI_SIGNERS : UInt64 := 2

namespace CpiList

abbrev CAP : UInt64 := 8
abbrev SIZE : UInt64 := 16 * CAP

@[inline] def entry (i : UInt64) : UInt64 := (i &&& (CAP - 1)) * 16

/-- New CPI account list on the caller's stack. -/
@[inline] def new : SolanaM CpiList := stackAlloc SIZE

/-- Entry `i` is `acc` with the given `writable` and `signer` meta flags. -/
@[inline] def set (l : CpiList) (i : UInt64) (acc : AccountView) (writable signer : Bool) :
    SolanaM Unit := do
  storeU64 l (entry i) acc
  storeU8 l (entry i + 8) (if writable then 1 else 0)
  storeU8 l (entry i + 9) (if signer then 1 else 0)

end CpiList

namespace Cpi

/-- Populate `SolAccountMetaC` and `SolAccountInfoC` arrays for `remaining` accounts. -/
def fillLoop (l metas infos i remaining : UInt64) : SolanaM Unit := do
  if h : remaining = 0 then return ()
  else
    let o := CpiList.entry i
    let acc ← loadU64 l o
    let w ← loadU8 l (o + 8)
    let s ← loadU8 l (o + 9)
    storeU64 metas o (AccountView.keyPtr acc)
    storeU8 metas (o + 8) w
    storeU8 metas (o + 9) s
    writeAccountInfo (infos + (i &&& (CpiList.CAP - 1)) * 56) acc
    fillLoop l metas infos (i + 1) (remaining - 1)
termination_by remaining.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < remaining.toNat := by
    have hne : remaining.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (remaining - 1).toNat < remaining.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Invoke `programKey` with `n` accounts from `l`, `dataLen` bytes of instruction data at
    `data`, and `nSigners` PDA signer seed sets at `signers`. -/
@[noinline] def invoke (programKey : Ptr) (l : CpiList) (n data dataLen signers nSigners : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n <= MAX_CPI_ACCOUNTS) Err.invalidArgument
  SolanaM.require (nSigners <= MAX_CPI_SIGNERS) Err.invalidArgument
  -- 40 B instruction + 16 B per meta + 56 B per info
  let buf ← stackAlloc (40 + 16 * CpiList.CAP + 56 * CpiList.CAP)
  let metas := buf + 40
  let infos := buf + 40 + 16 * CpiList.CAP
  fillLoop l metas infos 0 n
  writeInstruction buf programKey metas (n &&& (CpiList.CAP - 1)) data dataLen
  let rc ← sysInvokeSignedC buf infos (n &&& (CpiList.CAP - 1)) signers (nSigners &&& 3)
  SolanaM.require (rc == 0) rc

end Cpi

end Ratum.Core
