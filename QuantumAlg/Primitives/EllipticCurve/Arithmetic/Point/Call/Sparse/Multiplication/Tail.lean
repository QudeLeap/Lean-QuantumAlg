/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Reset

/-!
# Actual same-mask multiplication tails

The literal returned-Store chronology is forward, feedback, fresh backward
and full-capacity swap. Both original N sectors retain their full numerical
words and Reference. The feedback character uses the same original mask;
no density equality substitutes for its exact scalar operator relation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution (Store)
open EncodedBit.WindowLookup (resultConstant)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

private lemma multiplication_tail_operator
    (environment : (Control.model services).Environment) (store : Store ctx) :
    physical.tailOperator .multiplication environment store =
      (((physical.swapOperator environment
          (physical.controlledRecord (services := services) physical.backwardProgram .normal
            (physical.phaseRecord (services := services) .multiplication
              (physical.controlledRecord (services := services)
                physical.forwardProgram .normal store).1).1).1 *
        physical.controlledOperator physical.backwardProgram .normal environment
          (physical.phaseRecord (services := services) .multiplication
            (physical.controlledRecord (services := services)
                physical.forwardProgram .normal store).1).1) *
      physical.phaseOperator .multiplication environment
        (physical.controlledRecord (services := services)
                physical.forwardProgram .normal store).1) *
      physical.controlledOperator physical.forwardProgram .normal environment store) := rfl

private lemma forward_phase_reference
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let saved := product params data.within data.input data.numerator
    let initial := Inversion.Call.withNumerator
      (Inversion.Call.savedInitial (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags saved) 0
    let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      saved
    let forwarded : Store ctx :=
      (physical.controlledRecord (services := services) physical.forwardProgram .normal store).1
    (UnitaryOperator.prodTensor
      (physical.phaseOperator .multiplication environment forwarded *
        physical.controlledOperator physical.forwardProgram .normal environment store)
      (1 : UnitaryOperator Reference)).applyVec
        (Division.vector physical (Window.Enable.step capacity physical.stream physical.width
          physical.widthBound (initial, tail)) reference) =
      WalshHadamard.walshSign
        (resultConstant (forwarded.read (.storage physical.results.mask.toCStorageRef)))
        data.numerator •
        Division.vector physical (Window.Enable.step capacity physical.stream physical.width
          physical.widthBound (current, tail)) reference := by
  intro saved initial current forwarded
  have forward := sparse_multiplication_forward_active_reference physical data selected saved tail
    environment store reference
  change (UnitaryOperator.prodTensor
    (physical.controlledOperator physical.forwardProgram .normal environment store)
    (1 : UnitaryOperator Reference)).applyVec
      (Division.vector physical (Window.Enable.step capacity physical.stream physical.width
        physical.widthBound (initial, tail)) reference) =
    Division.vector physical (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound (current, tail)) reference at forward
  have phase := sparse_multiplication_active_phase_reference physical data selected tail separate
    environment forwarded reference
  change (UnitaryOperator.prodTensor
    (physical.phaseOperator .multiplication environment forwarded)
    (1 : UnitaryOperator Reference)).applyVec
      (Division.vector physical (Window.Enable.step capacity physical.stream physical.width
        physical.widthBound (current, tail)) reference) =
    WalshHadamard.walshSign
      (resultConstant (forwarded.read (.storage physical.results.mask.toCStorageRef)))
      data.numerator •
      Division.vector physical (Window.Enable.step capacity physical.stream physical.width
        physical.widthBound (current, tail)) reference at phase
  rw [← Circuit.reference_product, UnitaryOperator.mul_applyVec, forward, phase]

private lemma backward_swap_reference
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (value : Fin (2 ^ capacity)) (tail : Window.Address × Window.Extra capacity)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      value
    let recovered := Inversion.Call.recoveredNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      value
    (UnitaryOperator.prodTensor
      (physical.swapOperator environment
          (physical.controlledRecord (services := services)
                physical.backwardProgram .normal store).1 *
        physical.controlledOperator physical.backwardProgram .normal environment store)
      (1 : UnitaryOperator Reference)).applyVec
        (Division.vector physical (Window.Enable.step capacity physical.stream physical.width
          physical.widthBound (current, tail)) reference) =
      Division.vector physical (Swap.windowStep capacity
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (recovered, tail))) reference := by
  intro current recovered
  have backward := sparse_multiplication_backward_active_reference physical data selected value
    tail environment store reference
  change (UnitaryOperator.prodTensor
    (physical.controlledOperator physical.backwardProgram .normal environment store)
    (1 : UnitaryOperator Reference)).applyVec
      (Division.vector physical (Window.Enable.step capacity physical.stream physical.width
        physical.widthBound (current, tail)) reference) =
    Division.vector physical (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound (recovered, tail)) reference at backward
  rw [← Circuit.reference_product, UnitaryOperator.mul_applyVec, backward,
    Division.swap_reference]

/-- All four real tail stages retain the original full-Y character and physical Reference. -/
lemma sparse_multiplication_active_tail_reference
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    (outcome : Fin (2 ^ capacity))
    (mask : resultConstant (store.read (.storage physical.results.mask.toCStorageRef)) = outcome)
    {Reference : Register} (reference : Reference.Index) :
    let saved := product params data.within data.input data.numerator
    let initial := Inversion.Call.withNumerator
      (Inversion.Call.savedInitial (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags saved) 0
    let recovered := Inversion.Call.recoveredNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      saved
    (UnitaryOperator.prodTensor (physical.tailOperator .multiplication environment store)
      (1 : UnitaryOperator Reference)).applyVec
      (Division.vector physical
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (initial, tail)) reference) =
      WalshHadamard.walshSign outcome data.numerator •
        Division.vector physical (Swap.windowStep capacity
          (Window.Enable.step capacity physical.stream physical.width physical.widthBound
            (recovered, tail))) reference := by
  intro saved initial recovered
  let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
    saved
  let forwarded : Store ctx :=
    (physical.controlledRecord (services := services) physical.forwardProgram .normal store).1
  let feedback : Store ctx :=
    (physical.phaseRecord (services := services) .multiplication forwarded).1
  have first := forward_phase_reference physical data selected tail separate environment store
    reference
  have last := backward_swap_reference physical data selected saved tail environment feedback
    reference
  rw [multiplication_tail_operator, mul_assoc, ← Circuit.reference_product,
    UnitaryOperator.mul_applyVec, first, UnitaryOperator.applyVec_smul, last]
  exact congrArg (fun word => WalshHadamard.walshSign word data.numerator • _) mask

private lemma inactive_forward_phase_reference
    (state : Window.Raw capacity) (clean : Frame.numerator state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (disabled : (Frame.normalBit capacity).get state.1 = false)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1)
    (control : (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)
    (normal : (Frame.normalBit capacity).get
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1 =
        false)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let forwarded : Store ctx :=
      (physical.controlledRecord (services := services) physical.forwardProgram .normal store).1
    (UnitaryOperator.prodTensor
      (physical.phaseOperator .multiplication environment forwarded *
        physical.controlledOperator physical.forwardProgram .normal environment store)
      (1 : UnitaryOperator Reference)).applyVec (Division.vector physical state reference) =
      WalshHadamard.walshSign
        (resultConstant (forwarded.read (.storage physical.results.mask.toCStorageRef)))
        (Frame.work1 state.1) • Division.vector physical state reference := by
  intro forwarded
  have forward := sparse_multiplication_forward_disabled_reference physical environment store
    state pool control normal reference
  change (UnitaryOperator.prodTensor
    (physical.controlledOperator physical.forwardProgram .normal environment store)
    (1 : UnitaryOperator Reference)).applyVec (Division.vector physical state reference) =
    Division.vector physical state reference at forward
  have phase := sparse_multiplication_inactive_phase_reference physical state clean flags disabled
    separate environment forwarded reference
  change (UnitaryOperator.prodTensor
    (physical.phaseOperator .multiplication environment forwarded)
    (1 : UnitaryOperator Reference)).applyVec (Division.vector physical state reference) =
    WalshHadamard.walshSign
      (resultConstant (forwarded.read (.storage physical.results.mask.toCStorageRef)))
      (Frame.work1 state.1) • Division.vector physical state reference at phase
  rw [← Circuit.reference_product, UnitaryOperator.mul_applyVec, forward, phase]

private lemma inactive_backward_swap_reference
    (state : Window.Raw capacity)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1)
    (control : (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)
    (normal : (Frame.normalBit capacity).get
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1 =
        false)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor
      (physical.swapOperator environment
        (physical.controlledRecord (services := services)
          physical.backwardProgram .normal store).1 *
        physical.controlledOperator physical.backwardProgram .normal environment store)
      (1 : UnitaryOperator Reference)).applyVec (Division.vector physical state reference) =
      Division.vector physical (Swap.windowStep capacity state) reference := by
  have backward := sparse_multiplication_backward_disabled_reference physical environment store
    state pool control normal reference
  change (UnitaryOperator.prodTensor
    (physical.controlledOperator physical.backwardProgram .normal environment store)
    (1 : UnitaryOperator Reference)).applyVec (Division.vector physical state reference) =
    Division.vector physical state reference at backward
  rw [← Circuit.reference_product, UnitaryOperator.mul_applyVec, backward, Division.swap_reference]

/-- False N keeps arbitrary full binary payloads through both actual reused directions. -/
lemma sparse_multiplication_inactive_tail_reference
    (state : Window.Raw capacity) (clean : Frame.numerator state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (disabled : (Frame.normalBit capacity).get state.1 = false)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1)
    (control : (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)
    (normal : (Frame.normalBit capacity).get
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1 =
        false)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    (outcome : Fin (2 ^ capacity))
    (mask : resultConstant (store.read (.storage physical.results.mask.toCStorageRef)) = outcome)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (physical.tailOperator .multiplication environment store)
      (1 : UnitaryOperator Reference)).applyVec (Division.vector physical state reference) =
      WalshHadamard.walshSign outcome (Frame.work1 state.1) •
        Division.vector physical (Swap.windowStep capacity state) reference := by
  let forwarded : Store ctx :=
    (physical.controlledRecord (services := services) physical.forwardProgram .normal store).1
  let feedback : Store ctx :=
    (physical.phaseRecord (services := services) .multiplication forwarded).1
  have first := inactive_forward_phase_reference physical state clean flags disabled pool control
    normal separate environment store reference
  have last := inactive_backward_swap_reference physical state pool control normal environment
    feedback reference
  rw [multiplication_tail_operator, mul_assoc, ← Circuit.reference_product,
    UnitaryOperator.mul_applyVec, first, UnitaryOperator.applyVec_smul, last]
  exact congrArg (fun word => WalshHadamard.walshSign word (Frame.work1 state.1) • _) mask

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
