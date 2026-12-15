/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Scan
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation

/-!
# Actual candidate visits with runtime modulus input

The genuine division and continuant prefix feeds runtime modular validation.
The stored validation bit then chooses the original acceptance or cursor
advance. The mathematical modulus never selects this program's syntax.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

/-- The full active visit uses one stored division pair and its real quotient and remainder. -/
def visitWithDivision (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx
      (.product (.unsignedWord candidateWidth) (.unsignedWord candidateWidth))) :
    Circuit model ctx ctx :=
  .seq (candidatePrefix (model := model) (cellRead cells.cursor.numerator)
    (cellRead cells.cursor.denominator)
    (cellRead cells.cursor.previous) (cellRead cells.cursor.older) division cells.cursor.candidate)
    (.seq (validate (model := model) modulus base (cellRead cells.cursor.candidate)
      cells.zero cells.one
      cells.power cells.positive cells.valid)
      (selectCandidate (model := model) cells (.second (cellRead division))))

/-- The actual prefix, validation and selected branch determine a complete visit record. -/
def visitWithDivisionStep (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx
      (.product (.unsignedWord candidateWidth) (.unsignedWord candidateWidth)))
    (store : Store ctx) :
    Store ctx × (visitWithDivision (model := model) modulus base cells division).Path :=
  let materialized := candidatePrefixStep (model := model) (cellRead cells.cursor.numerator)
    (cellRead cells.cursor.denominator) (cellRead cells.cursor.previous)
    (cellRead cells.cursor.older) division cells.cursor.candidate store
  let validated := validateStep (model := model) modulus base (cellRead cells.cursor.candidate)
    cells.zero cells.one
    cells.power cells.positive cells.valid materialized.1
  let selected := selectCandidateRecord (model := model) cells (.second (cellRead division))
    validated.1
  (selected.1, (materialized.2, (validated.2, selected.2)))

/-- The actual visit composes its two deterministic prefixes and same-store classical selection. -/
lemma nativeScan_visitWithDivision_execute
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx
      (.product (.unsignedWord candidateWidth) (.unsignedWord candidateWidth)))
    {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (visitWithDivision (model := model) modulus base cells division).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        ((visitWithDivisionStep (model := model) modulus base cells division entry.1).1,
          (entry.2.1, (entry.2.2,
            (visitWithDivisionStep (model := model) modulus base cells division entry.1).2)))) := by
  simp only [visitWithDivision, Circuit.execute_seq, nativeCandidatePrefix_execute,
    nativeValidation_execute, selectCandidate_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
