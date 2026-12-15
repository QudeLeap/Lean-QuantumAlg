/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Composition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Support

/-!
# Complete CQ execution from the actual call's fixed child records

The same source record family supplies the true prefix and tail paths before
any input property or environment is chosen. The measured middle retains all
outcomes. Its original structural read survives each record, including paths
of zero mass. Concrete runtime save and phase implementations remain genuine
obligations of a caller instantiating these compositional lemmas.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {allowAllocation : Bool}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)
  (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (normalRecord : Store ctx → Store ctx ×
    (controlled layout stream width bounded .temporary children.normalForward).Path)
  (forwardRecord : Store ctx → Store ctx ×
    (controlled layout stream width bounded .normal children.reusedForward).Path)
  (backwardRecord : (mode : Control.Mode) → Store ctx → Store ctx ×
    (controlled layout stream width bounded mode children.reusedBackward).Path)
  (saveRecord : (kind : Kind) → Store ctx → Store ctx × (children.save kind).Path)
  (phaseRecord : (kind : Kind) → Store ctx → Store ctx × (phase layout children kind).Path)
  (swapRecord : Store ctx → Store ctx × (swap (services := services) layout
        (allowAllocation := allowAllocation)).Path)
  {shape : CShape} (input : CInputRef ctx shape)
  (outputsFree : ∀ index, (layout.results.output index).key ∉ input.storageKeys)
  (maskFree : layout.results.mask.key ∉ input.storageKeys)
  (normalRead : ∀ store, (normalRecord store).1.read input = store.read input)
  (forwardRead : ∀ store, (forwardRecord store).1.read input = store.read input)
  (backwardRead : ∀ mode store, (backwardRecord mode store).1.read input = store.read input)
  (saveRead : ∀ kind store, (saveRecord kind store).1.read input = store.read input)
  (phaseRead : ∀ kind store, (phaseRecord kind store).1.read input = store.read input)

include outputsFree maskFree normalRead forwardRead backwardRead saveRead phaseRead in
/-- Every actual measured chronological record retains the entire original structural input. -/
lemma complete_record_read
    (swapRead : ∀ store, (swapRecord store).1.read input = store.read input)
    (kind : Kind) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : ResetOutcome (services := services) layout) :
    let first := before layout children stream width bounded normalRecord saveRecord kind original.1
    let resetInput := (first.1, (original.2.1, (original.2.2, first.2)))
    let measured := layout.results.directWordRecord (oracles := .empty) (services := services)
      (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
      (wordDistinct layout .numerator) resetInput outcome
    (tail layout children stream width bounded forwardRecord backwardRecord phaseRecord
      swapRecord kind measured.1).1.read input = original.1.read input := by
  dsimp only
  refine (tail_read layout children stream width bounded forwardRecord backwardRecord
    phaseRecord swapRecord input forwardRead backwardRead phaseRead swapRead kind _).trans ?_
  refine (reset_record_read layout input outputsFree maskFree _ outcome).trans ?_
  exact before_read layout children stream width bounded normalRecord saveRecord input
    normalRead saveRead kind original.1

variable (normalOperator forwardOperator : Store ctx → UnitaryOperator ctx.register)
  (backwardOperator : Control.Mode → Store ctx → UnitaryOperator ctx.register)
  (saveOperator phaseOperator : Kind → Store ctx → UnitaryOperator ctx.register)
  (swapOperator : Store ctx → UnitaryOperator ctx.register)

/-- The full CQ equation of the actual prefix, measured reset and chronological tail. -/
def ExecutesStageRecords
    (environment : (Control.model services).Environment)
    (kind : Kind) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) : Prop :=
    let prefixRecord := before layout children stream width bounded normalRecord saveRecord kind
    let suffixRecord := tail layout children stream width bounded forwardRecord backwardRecord
      phaseRecord swapRecord kind
    let prefixOperator := beforeOperator layout children stream width bounded normalRecord
      normalOperator saveOperator kind
    let suffixOperator := tailOperator layout children stream width bounded forwardRecord
      backwardRecord phaseRecord forwardOperator backwardOperator phaseOperator swapOperator kind
    let prefixState :=
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (prefixOperator entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := prefixRecord entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2))))
    let resetState := (reset (services := services) layout).execute
      environment Reference prefixState
    (code layout children stream width bounded kind).execute environment Reference state =
      (resetState.applyUnitary fun entry => UnitaryOperator.prodTensor
        (suffixOperator entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := suffixRecord entry.1
          (result.1, (entry.2.1,
            (entry.2.2.1.1, (entry.2.2.1.2, (entry.2.2.2, result.2))))))

include outputsFree maskFree normalRead forwardRead backwardRead saveRead phaseRead in
/-- The existing call executes the composed supported children around its real full reset. -/
lemma code_execute_stage_records
    (property : CShape.Value shape → Prop)
    (environment : (Control.model services).Environment)
    (normalEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (controlled layout stream width bounded .temporary children.normalForward)
      normalRecord normalOperator environment)
    (forwardEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (controlled layout stream width bounded .normal children.reusedForward)
      forwardRecord forwardOperator environment)
    (backwardEquation : ∀ mode, Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (controlled layout stream width bounded mode children.reusedBackward)
      (backwardRecord mode) (backwardOperator mode) environment)
    (saveEquation : ∀ kind, Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input)) (children.save kind)
      (saveRecord kind) (saveOperator kind) environment)
    (phaseEquation : ∀ kind, Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input)) (phase layout children kind)
      (phaseRecord kind) (phaseOperator kind) environment)
    (swapEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input)) (swap (services := services) layout
        (allowAllocation := allowAllocation))
      swapRecord swapOperator environment)
    (kind : Kind) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ∀ original, 0 < (state.block original).mass →
      property (original.1.read input)) :
    ExecutesStageRecords layout children stream width bounded normalRecord forwardRecord
      backwardRecord saveRecord phaseRecord swapRecord normalOperator forwardOperator
      backwardOperator saveOperator phaseOperator swapOperator environment kind
      Reference state := by
  dsimp only [ExecutesStageRecords]
  exact code_execute_supported_record layout children stream width bounded kind
    (before layout children stream width bounded normalRecord saveRecord kind)
    (tail layout children stream width bounded forwardRecord backwardRecord phaseRecord
      swapRecord kind)
    (beforeOperator layout children stream width bounded normalRecord
      normalOperator saveOperator kind)
    (tailOperator layout children stream width bounded forwardRecord backwardRecord
      phaseRecord forwardOperator backwardOperator phaseOperator swapOperator kind)
    input outputsFree maskFree
    (before_read layout children stream width bounded normalRecord saveRecord input
      normalRead saveRead kind)
    property environment
    (before_hasStoreUnitaryRecordOn layout children stream width bounded normalRecord saveRecord
      normalOperator saveOperator input property environment normalRead normalEquation
      saveEquation kind)
    (tail_hasStoreUnitaryRecordOn layout children stream width bounded forwardRecord
      backwardRecord phaseRecord swapRecord forwardOperator backwardOperator phaseOperator
      swapOperator input property environment forwardRead backwardRead phaseRead
      forwardEquation backwardEquation phaseEquation swapEquation kind)
    Reference state supported

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record
