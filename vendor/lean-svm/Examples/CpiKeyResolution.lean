/-
  Examples.CpiKeyResolution
  Minimal Lean 4 sBPF v3 caller exercising Agave `translate_accounts_common` CPI account
  key-resolution across all 5 cases via `SystemProgram::Transfer(1_000)`:

  Accounts:
    0. `[]`            System Program (`11111111111111111111111111111111`)
    1. `[writable, S]` `payer`
    2. `[writable]`    `payee`
    3. `[]`            `unused`

  Instruction data: 1-byte `caseTag` (`0..=4`):
    0: `metas = [payer, payee]`,        `infos = [payer, payee]`
    1: `metas = [payer, payee]`,        `infos = [payee, payer]`
    2: `metas = [payer, payee]`,        `infos = [unused, payer, payee]`
    3: `metas = [payer, payee]`,        `infos = [payer]`
    4: `metas = [payer, payee, payee]`, `infos = [payee, payer]`
-/
import LeanSVM

open LeanSVM

namespace Examples.CpiKeyResolution

@[noinline] private def invokeTransfer (sysProg : AccountView) (buf metas infos data metasLen infosLen : UInt64) :
    SolanaM Unit := do
  LeanSVM.CPI.writeInstruction buf (AccountView.keyPtr sysProg) metas metasLen data 12
  let rc ← sysInvokeSignedC buf infos infosLen 0 0
  SolanaM.require (rc == 0) rc

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (sysProg, payer, payee, unused, ix, _progId) ← Input.parseStrict4 input
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU32 data 0 2
  storeU64 data 4 1000
  LeanSVM.CPI.writeMeta metas        payer 1 1
  LeanSVM.CPI.writeMeta (metas + 16) payee 1 0
  if tag == 0 then
    LeanSVM.CPI.writeAccountInfo infos        payer
    LeanSVM.CPI.writeAccountInfo (infos + 56) payee
    invokeTransfer sysProg buf metas infos data 2 2
  else if tag == 1 then
    LeanSVM.CPI.writeAccountInfo infos        payee
    LeanSVM.CPI.writeAccountInfo (infos + 56) payer
    invokeTransfer sysProg buf metas infos data 2 2
  else if tag == 2 then
    LeanSVM.CPI.writeAccountInfo infos         unused
    LeanSVM.CPI.writeAccountInfo (infos + 56)  payer
    LeanSVM.CPI.writeAccountInfo (infos + 112) payee
    invokeTransfer sysProg buf metas infos data 2 3
  else if tag == 3 then
    LeanSVM.CPI.writeAccountInfo infos payer
    invokeTransfer sysProg buf metas infos data 2 1
  else if tag == 4 then
    LeanSVM.CPI.writeMeta (metas + 32) payee 1 0
    LeanSVM.CPI.writeAccountInfo infos        payee
    LeanSVM.CPI.writeAccountInfo (infos + 56) payer
    invokeTransfer sysProg buf metas infos data 3 2
  else
    SolanaM.fail Err.invalidInstructionData

end Examples.CpiKeyResolution
