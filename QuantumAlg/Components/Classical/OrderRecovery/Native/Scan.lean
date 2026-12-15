/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Cursor
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Validation
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Actual continued-fraction candidate visit and selection

The division pair is live during one active visit. Its quotient materializes
the candidate; its remainder remains available to the rejection branch. The
selection reads the actual final validation bit, and only its chosen update
contributes events. Allocation and the outer active test belong to the lexical
scan assembly, so no inactive slot performs a synthetic division.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native

open Execution ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {modulusWidth candidateWidth : Nat}

/-- Actual cursor, result latches and modular-validation cells of one recovery scan. -/
structure ScanCells (ctx : RuntimeCtx kind) (modulusWidth candidateWidth : Nat) where
  cursor : CursorCells ctx candidateWidth
  selected : CWriteRef ctx (.unsignedWord candidateWidth)
  accepted : CWriteRef ctx .bit
  zero : CInputRef ctx (.unsignedWord candidateWidth)
  one : CInputRef ctx (.unsignedWord modulusWidth)
  power : CWriteRef ctx (.unsignedWord modulusWidth)
  positive : CWriteRef ctx .bit
  valid : CWriteRef ctx .bit

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- The two actual update bodies selected by the stored validation result. -/
def selectionChoice (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth))
    (value : CShape.Value .bit) : Circuit model ctx ctx :=
  if value.toBool then
    acceptCursor (model := model) (cellRead cells.cursor.candidate) (cellRead cells.valid)
      cells.selected cells.accepted cells.cursor.active
  else
    advanceCursor (model := model) cells.cursor remainder cells.zero

/-- The concrete store and branch-local path of the chosen update. -/
def selectionChoiceStep (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth))
    (value : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (selectionChoice (model := model) cells remainder value).Path :=
  match value with
  | .bit false =>
      advanceCursorStep (model := model) cells.cursor remainder cells.zero store
  | .bit true =>
      acceptCursorStep (model := model) (cellRead cells.cursor.candidate) (cellRead cells.valid)
        cells.selected cells.accepted cells.cursor.active store

private lemma selectionChoice_execute (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth))
    (value : CShape.Value .bit) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (selectionChoice (model := model) cells remainder value).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((selectionChoiceStep (model := model) cells remainder value entry.1).1,
          (entry.2.1, (entry.2.2,
            (selectionChoiceStep (model := model) cells remainder value entry.1).2)))) := by
  cases value with
  | bit value =>
      cases value
      · refine (nativeCursor_advance_execute cells.cursor remainder cells.zero
          Reference state).trans ?_
        congr 1
      · refine (nativeCursor_accept_execute (cellRead cells.cursor.candidate) (cellRead cells.valid)
          cells.selected cells.accepted cells.cursor.active Reference state).trans ?_
        congr 1

/-- The actual validation-bit read chooses the acceptance or Euclidean-advance body. -/
def selectCandidate (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth)) : Circuit model ctx ctx :=
  .ifBit (cellRead cells.valid) (selectionChoice (model := model) cells remainder (.bit true))
    (selectionChoice (model := model) cells remainder (.bit false))

/-- Retain the selected actual path in the fixed-arm path type. -/
private def selectCandidatePath (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth))
    (value : CShape.Value .bit)
    (path : (selectionChoice (model := model) cells remainder value).Path) :
    (selectCandidate (model := model) cells remainder).Path := by
  cases value with
  | bit value =>
      cases value
      · exact Sum.inr path
      · exact Sum.inl path

/-- Read the actual validation bit once and retain the same selected update and child path. -/
def selectCandidateRecord (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth)) (store : Store ctx) :
    Store ctx × (selectCandidate (model := model) cells remainder).Path :=
  let value := store.read (cellRead cells.valid)
  let selected := selectionChoiceStep (model := model) cells remainder value store
  (selected.1, selectCandidatePath cells remainder value selected.2)

/-- Selection preserves each quantum reference, service state and preceding history. -/
lemma selectCandidate_execute (cells : ScanCells ctx modulusWidth candidateWidth)
    (remainder : CInputRef ctx (.unsignedWord candidateWidth)) {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectCandidate (model := model) cells remainder).execute environment Reference state =
      state.mapClassical (fun entry =>
        let selected := selectCandidateRecord (model := model) cells remainder entry.1
        (selected.1, (entry.2.1, (entry.2.2, selected.2)))) := by
  refine (Circuit.execute_ifBitStoreRecord (cellRead cells.valid)
    (selectionChoice (model := model) cells remainder (.bit true))
    (selectionChoice (model := model) cells remainder (.bit false)) environment
    (selectionChoiceStep (model := model) cells remainder (.bit true))
    (selectionChoiceStep (model := model) cells remainder (.bit false))
    (fun reference {_} _ initial => selectionChoice_execute cells remainder (.bit true)
      reference initial)
    (fun reference {_} _ initial => selectionChoice_execute cells remainder (.bit false)
      reference initial) Reference state).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only [selectCandidateRecord, Circuit.ifBitStoreRecord]
  generalize entry.1.read (cellRead cells.valid) = value
  cases value with
  | bit value => cases value <;> rfl

/-- The full active visit uses one stored division pair and its real quotient and remainder. -/
def visitWithDivision (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx
      (.product (.unsignedWord candidateWidth) (.unsignedWord candidateWidth))) :
    Circuit model ctx ctx :=
  .seq (candidatePrefix (model := model) (cellRead cells.cursor.numerator)
    (cellRead cells.cursor.denominator)
    (cellRead cells.cursor.previous) (cellRead cells.cursor.older) division cells.cursor.candidate)
    (.seq (validate (model := model) spec base (cellRead cells.cursor.candidate)
      cells.zero cells.one
      cells.power cells.positive cells.valid)
      (selectCandidate (model := model) cells (.second (cellRead division))))

/-- The actual prefix, validation and selected branch determine a complete visit record. -/
def visitWithDivisionStep (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx
      (.product (.unsignedWord candidateWidth) (.unsignedWord candidateWidth)))
    (store : Store ctx) :
    Store ctx × (visitWithDivision (model := model) spec base cells division).Path :=
  let materialized := candidatePrefixStep (model := model) (cellRead cells.cursor.numerator)
    (cellRead cells.cursor.denominator) (cellRead cells.cursor.previous)
    (cellRead cells.cursor.older) division cells.cursor.candidate store
  let validated := validateStep (model := model) spec base (cellRead cells.cursor.candidate)
    cells.zero cells.one
    cells.power cells.positive cells.valid materialized.1
  let selected := selectCandidateRecord (model := model) cells (.second (cellRead division))
    validated.1
  (selected.1, (materialized.2, (validated.2, selected.2)))

/-- The actual visit composes its two deterministic prefixes and same-store classical selection. -/
lemma nativeScan_visitWithDivision_execute (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx
      (.product (.unsignedWord candidateWidth) (.unsignedWord candidateWidth)))
    {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (visitWithDivision (model := model) spec base cells division).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        ((visitWithDivisionStep (model := model) spec base cells division entry.1).1,
          (entry.2.1, (entry.2.2,
            (visitWithDivisionStep (model := model) spec base cells division entry.1).2)))) := by
  simp only [visitWithDivision, Circuit.execute_seq, nativeCandidatePrefix_execute,
    nativeValidation_execute, selectCandidate_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native
