/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Sandwich
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset.Blocks

/-!
# Complete block algebra at abstract call stages

Path finiteness is instantiated for abstract child circuits here. Concrete
arithmetic consumers reuse these records and operators without unfolding their
EEA programs. Every original Store fiber and all three actual child paths are
retained; classical updates need not be injective.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record

noncomputable section

open Execution
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {allowAllocation : Bool}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (layout : Layout encoding capacity ctx)
  (first last : Circuit (Control.model services) ctx ctx allowAllocation)

/-- The complete input label before any chronological call stage. -/
abbrev StageInput (History : Type) := Store ctx × (services.HiddenState × History)

/-- The input history extended by the actual abstract prefix path. -/
abbrev StageBefore (History : Type) :=
  Store ctx × (services.HiddenState × (History × first.Path))

/-- The actual reset retains that prefix path and appends its own entire path. -/
abbrev StageReset (History : Type) :=
  Store ctx × (services.HiddenState ×
    ((History × first.Path) × (reset (services := services) layout).Path))

/-- Final history association used by the original three-stage call. -/
abbrev StageOutput (History : Type) :=
  Store ctx × (services.HiddenState ×
    (History × (first.Path × ((reset (services := services) layout).Path × last.Path))))

variable (firstRecord : Store ctx → Store ctx × first.Path)
  (lastRecord : Store ctx → Store ctx × last.Path)

/-- The actual prefix writes its Store beside the unchanged service state and incoming history. -/
def stageBeforeLabel {History : Type}
    (original : StageInput (ctx := ctx) (services := services) History) :
    StageBefore first History :=
  let next := firstRecord original.1
  (next.1, (original.2.1, (original.2.2, next.2)))

/-- The exact owned reset record, including every original history component. -/
def stageResetLabel {History : Type} (original : StageBefore first History)
    (path : ResetOutcome (services := services) layout) : StageReset layout first History :=
  layout.results.directWordRecord (oracles := .empty) (services := services)
    (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
    (wordDistinct layout .numerator) original path

/-- The actual suffix restores the call's original chronological history association. -/
def stageAfterLabel {History : Type} (original : StageReset layout first History) :
    StageOutput layout first last History :=
  let next := lastRecord original.1
  (next.1, (original.2.1,
    (original.2.2.1.1, (original.2.2.1.2, (original.2.2.2, next.2)))))

/-- One complete original label and one actual reset outcome select the entire returned label. -/
def stageCompleteRecord {History : Type}
    (original : StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) layout) : StageOutput layout first last History :=
  stageAfterLabel layout first last lastRecord
    (stageResetLabel layout first (stageBeforeLabel first firstRecord original) path)

variable (firstOperator lastOperator : Store ctx → UnitaryOperator ctx.register)
  (environment : (Control.model services).Environment)

/-- The full Reference-aware Kraus product uses precisely the two actual intermediate Stores. -/
def stageOperator {History : Type} (Reference : Register)
    (original : StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) layout) :
    HilbertOperator (ctx.register.prod Reference) :=
  let prepared := stageBeforeLabel first firstRecord original
  let measured := stageResetLabel layout first prepared path
  (UnitaryOperator.prodTensor (lastOperator measured.1)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      resetKraus layout prepared.1 path environment.quantum Reference *
        (UnitaryOperator.prodTensor (firstOperator original.1)
          (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

/-- The same mathematical three-stage state expression as the original actual-call equation. -/
def stageState {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ExecutionState (StageOutput layout first last History) (ctx.register.prod Reference) :=
  let prepared := (state.applyUnitary fun original => UnitaryOperator.prodTensor
    (firstOperator original.1) (1 : UnitaryOperator Reference)).mapClassical
      (stageBeforeLabel first firstRecord)
  let measured := (reset (services := services) layout).execute environment Reference prepared
  (measured.applyUnitary fun original => UnitaryOperator.prodTensor
    (lastOperator original.1) (1 : UnitaryOperator Reference)).mapClassical
      (stageAfterLabel layout first last lastRecord)

/-- Abstract-stage path dictionaries are constructed before any concrete arithmetic is supplied. -/
lemma stageState_blocks {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (returned : StageOutput layout first last History) :
    ((stageState layout first last firstRecord lastRecord firstOperator lastOperator
      environment state).block returned).matrix =
      ∑ original : StageInput (ctx := ctx) (services := services) History,
        ∑ path : ResetOutcome (services := services) layout,
          if stageCompleteRecord layout first last firstRecord lastRecord original path = returned
          then
            let branch := stageOperator layout first firstRecord firstOperator lastOperator
              environment Reference original path
            branch * (state.block original).matrix * branch.conjTranspose
          else 0 := by
  refine Instrument.retained_unitary_sandwich_blocks
    (Original := StageInput (ctx := ctx) (services := services) History)
    (Before := StageBefore first History)
    (Outcome := ResetOutcome (services := services) layout)
    (After := StageReset layout first History)
    (Result := StageOutput layout first last History)
    (R := ctx.register.prod Reference) state
    (stageBeforeLabel first firstRecord)
    (fun original => UnitaryOperator.prodTensor
      (firstOperator original.1) (1 : UnitaryOperator Reference))
    ((reset (services := services) layout).execute environment Reference)
    (stageResetLabel layout first)
    (fun original path => resetKraus layout original.1 path environment.quantum Reference)
    ?_
    (stageAfterLabel layout first last lastRecord)
    (fun original => UnitaryOperator.prodTensor
      (lastOperator original.1) (1 : UnitaryOperator Reference)) returned
  intro incoming selected
  refine (reset_blocks layout environment (Reference := Reference)
    (History := History × first.Path) incoming selected).trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  by_cases chosen : stageResetLabel layout first original outcome = selected
  · have direct : layout.results.directWordRecord (oracles := .empty) (services := services)
        (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
        (wordDistinct layout .numerator) original outcome = selected := chosen
    simp only [ite_eq_left direct, ite_eq_left chosen]
  · have direct : layout.results.directWordRecord (oracles := .empty) (services := services)
        (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
        (wordDistinct layout .numerator) original outcome ≠ selected := chosen
    simp only [ite_eq_right direct, ite_eq_right chosen]


variable (children : FixedChildren ctx services allowAllocation) (stream : Fin 2) (width : Nat)
  (bounded : width ≤ 15)
  (normalPath : Store ctx → Store ctx ×
    (controlled layout stream width bounded .temporary children.normalForward).Path)
  (forwardPath : Store ctx → Store ctx ×
    (controlled layout stream width bounded .normal children.reusedForward).Path)
  (backwardPath : (mode : Control.Mode) → Store ctx → Store ctx ×
    (controlled layout stream width bounded mode children.reusedBackward).Path)
  (savePath : (kind : Kind) → Store ctx → Store ctx × (children.save kind).Path)
  (phasePath : (kind : Kind) → Store ctx → Store ctx × (phase layout children kind).Path)
  (swapPath : Store ctx → Store ctx × (swap (services := services) layout
        (allowAllocation := allowAllocation)).Path)
  (normalMatrix forwardMatrix : Store ctx → UnitaryOperator ctx.register)
  (backwardMatrix : Control.Mode → Store ctx → UnitaryOperator ctx.register)
  (saveMatrix phaseMatrix : Kind → Store ctx → UnitaryOperator ctx.register)
  (swapMatrix : Store ctx → UnitaryOperator ctx.register)

/-- The original actual-stage contract yields complete blocks before arithmetic specialization. -/
lemma executes_stage_records_blocks
    (kind : Kind) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (actual : ExecutesStageRecords layout children stream width bounded normalPath forwardPath
      backwardPath savePath phasePath swapPath normalMatrix forwardMatrix backwardMatrix
      saveMatrix phaseMatrix swapMatrix environment kind Reference state)
    (returned : StageOutput layout
      (beforeReset layout children stream width bounded kind)
      (Call.tail layout children stream width bounded kind) History) :
    let headRecord := before layout children stream width bounded normalPath savePath kind
    let endRecord := tail layout children stream width bounded forwardPath backwardPath
      phasePath swapPath kind
    let headOperator := beforeOperator layout children stream width bounded normalPath
      normalMatrix saveMatrix kind
    let endOperator := tailOperator layout children stream width bounded forwardPath backwardPath
      phasePath forwardMatrix backwardMatrix phaseMatrix swapMatrix kind
    (((code layout children stream width bounded kind).execute environment Reference state).block
      returned).matrix =
        ∑ original : StageInput (ctx := ctx) (services := services) History,
          ∑ path : ResetOutcome (services := services) layout,
            if stageCompleteRecord layout
              (beforeReset layout children stream width bounded kind)
              (Call.tail layout children stream width bounded kind)
              headRecord endRecord original path = returned then
              let branch := stageOperator layout
                (beforeReset layout children stream width bounded kind) headRecord
                headOperator endOperator environment Reference original path
              branch * (state.block original).matrix * branch.conjTranspose
            else 0 := by
  dsimp only
  have stages : (code layout children stream width bounded kind).execute
      environment Reference state =
        stageState layout (beforeReset layout children stream width bounded kind)
          (Call.tail layout children stream width bounded kind)
          (before layout children stream width bounded normalPath savePath kind)
          (tail layout children stream width bounded forwardPath backwardPath
            phasePath swapPath kind)
          (beforeOperator layout children stream width bounded normalPath
            normalMatrix saveMatrix kind)
          (tailOperator layout children stream width bounded forwardPath backwardPath phasePath
            forwardMatrix backwardMatrix phaseMatrix swapMatrix kind) environment state := actual
  rw [stages]
  exact stageState_blocks layout _ _ _ _ _ _ environment state returned

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record
