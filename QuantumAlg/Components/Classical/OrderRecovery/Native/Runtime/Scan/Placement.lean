/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Scan.Placement

/-!
# Runtime inputs through the actual division workspace

The original modulus and base references are lifted through the same real
quotient/remainder allocation. The exact matching release returns the outer
store and complete visit path, preserving reference and service state.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

/-- The full actual visit operates under its own quotient/remainder allocation. -/
def placedVisit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) :
    Circuit model (scanDivisionCtx ctx candidateWidth) (scanDivisionCtx ctx candidateWidth) :=
  visitWithDivision (model := model)
    (modulus.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (base.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (scanDivisionCell ctx candidateWidth)

/-- A single active visit allocates and releases exactly its own real division pair. -/
def activeVisit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) : Circuit model ctx ctx :=
  .workspace ctx ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
    ctx.canonicalFreshKey_fresh (placedVisit (model := model) modulus base cells)

/-- Concrete outer storage and the actual visit path after its matching lexical release. -/
def activeVisitStep (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx) :
    Store ctx × (activeVisit (model := model) modulus base cells).Path :=
  let visited := visitWithDivisionStep (model := model)
    (modulus.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (base.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (scanDivisionCell ctx candidateWidth)
    (store.pushWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
  (Store.popWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
    ctx.canonicalFreshKey_fresh visited.1, visited.2)

/-- The actual workspace interpreter returns the exact outer store and same internal visit path. -/
lemma nativeScan_activeVisit_execute (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (activeVisit (model := model) modulus base cells).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((activeVisitStep (model := model) modulus base cells entry.1).1,
          (entry.2.1, (entry.2.2,
            (activeVisitStep (model := model) modulus base cells entry.1).2)))) := by
  refine (Circuit.execute_workspace_mapClassical (environment := environment) ctx.canonicalFreshKey
    (cursorDivisionShape candidateWidth) ctx.canonicalFreshKey_fresh
    (placedVisit (model := model) modulus base cells)
    (fun entry =>
      let next := visitWithDivisionStep (model := model)
        (modulus.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
          ctx.canonicalFreshKey_fresh)
        (base.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
          ctx.canonicalFreshKey_fresh)
        (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
          ctx.canonicalFreshKey_fresh)
        (scanDivisionCell ctx candidateWidth) entry.1
      ((next.1, entry.2), next.2))
    (nativeScan_visitWithDivision_execute _ _ _ _) Reference state).trans ?_
  congr 1

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
