/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Fixed full records of the actual common-call stages

These functions compose records of the already fixed children. They do not
construct circuits. Every child path, including the actual control envelope,
is retained in the original before-reset and tail sequence. Full structural
input preservation is transported through the actual returned Stores.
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

/-- The real normal EEA record precedes the save only in the division branch. -/
def before : (kind : Kind) → Store ctx → Store ctx ×
    (beforeReset layout children stream width bounded kind).Path
  | .division => Circuit.sequenceStoreRecord
      (controlled layout stream width bounded .temporary children.normalForward)
      (children.save .division) normalRecord (saveRecord .division)
  | .multiplication => saveRecord .multiplication

/-- The actual temporary-control reverse precedes phase feedback and the final swap. -/
def divisionTail : Store ctx → Store ctx ×
    (Call.divisionTail layout children stream width bounded).Path :=
  Circuit.sequenceStoreRecord
    (controlled layout stream width bounded .temporary children.reusedBackward)
    ((phase layout children .division).seq (swap (services := services) layout
        (allowAllocation := allowAllocation)))
    (backwardRecord .temporary)
    (Circuit.sequenceStoreRecord (phase layout children .division)
      (swap (services := services) layout
        (allowAllocation := allowAllocation)) (phaseRecord .division) swapRecord)

/-- The actual normal-control forward and reverse surround the full-mask phase record. -/
def multiplicationTail : Store ctx → Store ctx ×
    (Call.multiplicationTail layout children stream width bounded).Path :=
  Circuit.sequenceStoreRecord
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

/-- Select only the same fixed arithmetic kind as the existing caller. -/
def tail : (kind : Kind) → Store ctx → Store ctx ×
    (Call.tail layout children stream width bounded kind).Path
  | .division => divisionTail layout children stream width bounded
      backwardRecord phaseRecord swapRecord
  | .multiplication => multiplicationTail layout children stream width bounded
      forwardRecord backwardRecord phaseRecord swapRecord

variable {shape : CShape} (input : CInputRef ctx shape)

/-- Both real prefix branches retain the entire original input, component by component. -/
lemma before_read
    (normalRead : ∀ store, (normalRecord store).1.read input = store.read input)
    (saveRead : ∀ kind store, (saveRecord kind store).1.read input = store.read input)
    (kind : Kind) (store : Store ctx) :
    (before layout children stream width bounded normalRecord saveRecord kind store).1.read input =
      store.read input := by
  cases kind with
  | division => exact (saveRead .division (normalRecord store).1).trans (normalRead store)
  | multiplication => exact saveRead .multiplication store

/-- Every actual reverse/phase/swap Store is used, including the complete inactive branches. -/
lemma tail_read
    (forwardRead : ∀ store, (forwardRecord store).1.read input = store.read input)
    (backwardRead : ∀ mode store, (backwardRecord mode store).1.read input = store.read input)
    (phaseRead : ∀ kind store, (phaseRecord kind store).1.read input = store.read input)
    (swapRead : ∀ store, (swapRecord store).1.read input = store.read input)
    (kind : Kind) (store : Store ctx) :
    (tail layout children stream width bounded forwardRecord backwardRecord
      phaseRecord swapRecord kind store).1.read input = store.read input := by
  cases kind with
  | division =>
      exact (swapRead (phaseRecord .division (backwardRecord .temporary store).1).1).trans
        ((phaseRead .division (backwardRecord .temporary store).1).trans
          (backwardRead .temporary store))
  | multiplication =>
      exact (swapRead
        (backwardRecord .normal (phaseRecord .multiplication (forwardRecord store).1).1).1).trans
        ((backwardRead .normal (phaseRecord .multiplication (forwardRecord store).1).1).trans
          ((phaseRead .multiplication (forwardRecord store).1).trans (forwardRead store)))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Record
