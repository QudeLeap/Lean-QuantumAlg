/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Stages
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support

/-!
# Supported unitary composition of the actual call prefix and tails

Each next unitary is evaluated on the previous child's actual returned Store.
The independently fixed record family is unchanged when support identifies
those unitaries. These are composition lemmas for real children, not a
construction of the still-required runtime save or phase implementations.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record

noncomputable section

open Execution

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
  (normalOperator forwardOperator : Store ctx → UnitaryOperator ctx.register)
  (backwardOperator : Control.Mode → Store ctx → UnitaryOperator ctx.register)
  (saveOperator phaseOperator : Kind → Store ctx → UnitaryOperator ctx.register)
  (swapOperator : Store ctx → UnitaryOperator ctx.register)

/-- The real save sees the Store returned by the normal EEA in the division prefix. -/
def beforeOperator : Kind → Store ctx → UnitaryOperator ctx.register
  | .division, store => saveOperator .division (normalRecord store).1 * normalOperator store
  | .multiplication, store => saveOperator .multiplication store

/-- Ordered tail products use every actual intermediate Store and the original static kind. -/
def tailOperator : Kind → Store ctx → UnitaryOperator ctx.register
  | .division, store =>
      (swapOperator (phaseRecord .division (backwardRecord .temporary store).1).1 *
        phaseOperator .division (backwardRecord .temporary store).1) *
        backwardOperator .temporary store
  | .multiplication, store =>
      ((swapOperator
          (backwardRecord .normal (phaseRecord .multiplication (forwardRecord store).1).1).1 *
        backwardOperator .normal (phaseRecord .multiplication (forwardRecord store).1).1) *
        phaseOperator .multiplication (forwardRecord store).1) * forwardOperator store

variable {shape : CShape} (input : CInputRef ctx shape)
  (property : CShape.Value shape → Prop)
  (environment : (Control.model services).Environment)

/-- The genuine prefix preserves support before the measured reset is reached. -/
lemma before_hasStoreUnitaryRecordOn
    (normalRead : ∀ store, (normalRecord store).1.read input = store.read input)
    (normalEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (controlled layout stream width bounded .temporary children.normalForward)
      normalRecord normalOperator environment)
    (saveEquation : ∀ kind, Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input)) (children.save kind)
      (saveRecord kind) (saveOperator kind) environment)
    (kind : Kind) :
    Circuit.HasStoreUnitaryRecordOn (fun store => property (store.read input))
      (beforeReset layout children stream width bounded kind)
      (before layout children stream width bounded normalRecord saveRecord kind)
      (beforeOperator layout children stream width bounded normalRecord
        normalOperator saveOperator kind) environment := by
  cases kind with
  | division =>
      exact Circuit.HasStoreUnitaryRecordOn.seq
        (controlled layout stream width bounded .temporary children.normalForward)
        (children.save .division) normalRecord (saveRecord .division)
        normalOperator (saveOperator .division) environment
        (fun store => property (store.read input)) (fun store => property (store.read input))
        normalEquation (saveEquation .division)
        (fun store proper => Eq.mp (congrArg property (normalRead store).symm) proper)
  | multiplication => exact saveEquation .multiplication

/-- The real tail uses only support transported along its own chronological records. -/
lemma tail_hasStoreUnitaryRecordOn
    (forwardRead : ∀ store, (forwardRecord store).1.read input = store.read input)
    (backwardRead : ∀ mode store, (backwardRecord mode store).1.read input = store.read input)
    (phaseRead : ∀ kind store, (phaseRecord kind store).1.read input = store.read input)
    (forwardEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (controlled layout stream width bounded .normal children.reusedForward)
      forwardRecord forwardOperator environment)
    (backwardEquation : ∀ mode, Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (controlled layout stream width bounded mode children.reusedBackward)
      (backwardRecord mode) (backwardOperator mode) environment)
    (phaseEquation : ∀ kind, Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input)) (phase layout children kind)
      (phaseRecord kind) (phaseOperator kind) environment)
    (swapEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input)) (swap (services := services) layout
        (allowAllocation := allowAllocation))
      swapRecord swapOperator environment)
    (kind : Kind) :
    Circuit.HasStoreUnitaryRecordOn (fun store => property (store.read input))
      (Call.tail layout children stream width bounded kind)
      (tail layout children stream width bounded forwardRecord backwardRecord
        phaseRecord swapRecord kind)
      (tailOperator layout children stream width bounded forwardRecord backwardRecord
        phaseRecord forwardOperator backwardOperator phaseOperator swapOperator kind)
      environment := by
  let allowed := fun store : Store ctx => property (store.read input)
  cases kind with
  | division =>
      have finish := Circuit.HasStoreUnitaryRecordOn.seq
        (phase layout children .division) (swap (services := services) layout
        (allowAllocation := allowAllocation))
        (phaseRecord .division) swapRecord (phaseOperator .division) swapOperator
        environment allowed allowed (phaseEquation .division) swapEquation
        (fun store proper => Eq.mp (congrArg property (phaseRead .division store).symm) proper)
      exact Circuit.HasStoreUnitaryRecordOn.seq
        (controlled layout stream width bounded .temporary children.reusedBackward)
        ((phase layout children .division).seq (swap (services := services) layout
        (allowAllocation := allowAllocation)))
        (backwardRecord .temporary)
        (Circuit.sequenceStoreRecord (phase layout children .division)
          (swap (services := services) layout
        (allowAllocation := allowAllocation)) (phaseRecord .division) swapRecord)
        (backwardOperator .temporary)
        (fun store => swapOperator (phaseRecord .division store).1 * phaseOperator .division store)
        environment allowed allowed (backwardEquation .temporary) finish
        (fun store proper => Eq.mp
          (congrArg property (backwardRead .temporary store).symm) proper)
  | multiplication =>
      have reverse := Circuit.HasStoreUnitaryRecordOn.seq
        (controlled layout stream width bounded .normal children.reusedBackward)
        (swap (services := services) layout
        (allowAllocation := allowAllocation)) (backwardRecord .normal) swapRecord
        (backwardOperator .normal) swapOperator environment allowed allowed
        (backwardEquation .normal) swapEquation
        (fun store proper => Eq.mp (congrArg property (backwardRead .normal store).symm) proper)
      have feedback := Circuit.HasStoreUnitaryRecordOn.seq
        (phase layout children .multiplication)
        ((controlled layout stream width bounded .normal children.reusedBackward).seq
          (swap (services := services) layout
        (allowAllocation := allowAllocation))) (phaseRecord .multiplication)
        (Circuit.sequenceStoreRecord
          (controlled layout stream width bounded .normal children.reusedBackward)
          (swap (services := services) layout
        (allowAllocation := allowAllocation)) (backwardRecord .normal) swapRecord)
        (phaseOperator .multiplication)
        (fun store =>
          swapOperator (backwardRecord .normal store).1 * backwardOperator .normal store)
        environment allowed allowed (phaseEquation .multiplication) reverse
        (fun store proper => Eq.mp
          (congrArg property (phaseRead .multiplication store).symm) proper)
      exact Circuit.HasStoreUnitaryRecordOn.seq
        (controlled layout stream width bounded .normal children.reusedForward)
        ((phase layout children .multiplication).seq
          ((controlled layout stream width bounded .normal children.reusedBackward).seq
            (swap (services := services) layout
        (allowAllocation := allowAllocation)))) forwardRecord
        (Circuit.sequenceStoreRecord (phase layout children .multiplication)
          ((controlled layout stream width bounded .normal children.reusedBackward).seq
            (swap (services := services) layout
        (allowAllocation := allowAllocation))) (phaseRecord .multiplication)
          (Circuit.sequenceStoreRecord
            (controlled layout stream width bounded .normal children.reusedBackward)
            (swap (services := services) layout
        (allowAllocation := allowAllocation)) (backwardRecord .normal) swapRecord))
        forwardOperator
        (fun store =>
          (swapOperator (backwardRecord .normal (phaseRecord .multiplication store).1).1 *
            backwardOperator .normal (phaseRecord .multiplication store).1) *
            phaseOperator .multiplication store)
        environment allowed allowed forwardEquation feedback
        (fun store proper => Eq.mp (congrArg property (forwardRead store).symm) proper)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record
