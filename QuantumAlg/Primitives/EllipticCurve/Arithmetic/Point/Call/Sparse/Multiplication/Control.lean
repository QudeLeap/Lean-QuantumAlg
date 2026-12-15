/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Save
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Initial

/-!
# The genuine normal-control envelopes of multiplication's reused directions

The private composition argument is instantiated internally by the literal
reused forward and fresh backward. Their inactive numerical contract accepts
arbitrary original binary payloads and saved A. Only the actual cleared-pool,
internal-control and N reads are required; every original Reference is retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution (Store)
open EncodedBit.WindowLookup (encodedReferenceVector)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

private lemma normal_control_reference
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : (Control.model services).Environment) (store : Store ctx)
    (initial final : Window.Raw capacity)
    (actual : program.applyNormalized environment.quantum
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Enable.step capacity physical.stream physical.width
            physical.widthBound initial)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode final)))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.controlledOperator program .normal environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires initial reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound final)
        reference := by
  have before := Division.native_reference physical
    (Window.Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
    environment.quantum initial _
    ((Window.Enable.inverseProgram_realizes capacity physical.stream physical.width
      physical.widthBound environment.quantum).apply_encoded_ket initial) reference
  have middle := Division.native_reference physical program environment.quantum _ final
    actual reference
  have after := Division.native_reference physical
    (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
    environment.quantum final _
    ((Window.Enable.program_realizes capacity physical.stream physical.width
      physical.widthBound environment.quantum).apply_encoded_ket final) reference
  change (UnitaryOperator.prodTensor
    (physical.nativeOperator
      (Window.Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
      environment store) (1 : UnitaryOperator Reference)).applyVec
    (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires initial reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound initial)
        reference at before
  change (UnitaryOperator.prodTensor (physical.nativeOperator program environment store)
    (1 : UnitaryOperator Reference)).applyVec
    (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound initial)
      reference) =
        encodedReferenceVector (QubitLayout.canonical _) physical.sameWires final reference
          at middle
  change (UnitaryOperator.prodTensor
    (physical.nativeOperator
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
      environment store) (1 : UnitaryOperator Reference)).applyVec
    (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires final reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound final)
        reference at after
  dsimp only [Parameters.nativeOperator] at before middle after
  change (UnitaryOperator.prodTensor
    (((Control.placed capacity physical.frame.window
      (Window.Enable.program capacity physical.stream physical.width
        physical.widthBound)).matrix environment.quantum *
      (EncodedBit.StoredPhase.nativeAt (encoding := Window.encoding capacity)
        (QubitLayout.canonical _) physical.sameWires program).matrix environment.quantum) *
      (Control.placed capacity physical.frame.window
        (Window.Enable.inverseProgram capacity physical.stream physical.width
          physical.widthBound)).matrix environment.quantum)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [Division.placed_matrix physical, Division.placed_matrix physical,
    ← Circuit.reference_product, ← Circuit.reference_product,
    UnitaryOperator.mul_applyVec, before, UnitaryOperator.mul_applyVec, middle, after]

/-- The actual reused forward fixes every inactive binary input, including arbitrary saved A. -/
lemma sparse_multiplication_forward_disabled_reference
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity)
    (clean : Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1)
    (control : (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1 =
        false)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.controlledOperator physical.forwardProgram .normal environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference := by
  have body : physical.forwardProgram.applyNormalized environment.quantum
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Enable.step capacity physical.stream physical.width
            physical.widthBound state)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Enable.step capacity physical.stream physical.width
            physical.widthBound state))) := by
    apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
      (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
    exact Inversion.Reuse.forward_apply_disabled (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin physical.nontrivial environment.quantum _ clean control disabled
  have actual := normal_control_reference physical physical.forwardProgram environment store
    state _ body reference
  exact actual.trans (congrArg (fun raw : Window.Raw capacity =>
    encodedReferenceVector (QubitLayout.canonical _) physical.sameWires raw reference)
      (Window.Enable.step_step capacity physical.stream physical.width physical.widthBound state))

/-- The fresh reused backward has the same complete inactive identity and original Reference. -/
lemma sparse_multiplication_backward_disabled_reference
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity)
    (clean : Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1)
    (control : (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1 =
        false)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.controlledOperator physical.backwardProgram .normal environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference := by
  have body : physical.backwardProgram.applyNormalized environment.quantum
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Enable.step capacity physical.stream physical.width
            physical.widthBound state)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Enable.step capacity physical.stream physical.width
            physical.widthBound state))) := by
    apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
      (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
    exact Inversion.Reuse.backward_apply_disabled (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin physical.nontrivial environment.quantum _ clean control disabled
  have actual := normal_control_reference physical physical.backwardProgram environment store
    state _ body reference
  exact actual.trans (congrArg (fun raw : Window.Raw capacity =>
    encodedReferenceVector (QubitLayout.canonical _) physical.sameWires raw reference)
      (Window.Enable.step_step capacity physical.stream physical.width physical.widthBound state))


/-- The actual reused forward starts at the same reset seed and retains the real E envelope. -/
lemma sparse_multiplication_forward_active_reference
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (value : Fin (2 ^ capacity)) (tail : Window.Address × Window.Extra capacity)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let initial := Inversion.Call.withNumerator
      (Inversion.Call.savedInitial (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags value) 0
    let final := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      value
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.controlledOperator physical.forwardProgram .normal environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (initial, tail)) reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (final, tail)) reference := by
  intro initial final
  apply normal_control_reference physical physical.forwardProgram environment store
  rw [Window.Enable.step_step]
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  exact Inversion.Call.savedInitial_cleared_forward (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.numerator data.flags value physical.nontrivial
    data.low_coprime data.low_positive data.low_bounded selected environment.quantum

/-- Fresh reused backward returns the complete original seed beside the same physical suffix. -/
lemma sparse_multiplication_backward_active_reference
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (value : Fin (2 ^ capacity)) (tail : Window.Address × Window.Extra capacity)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let initial := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      value
    let final := Inversion.Call.recoveredNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      value
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.controlledOperator physical.backwardProgram .normal environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (initial, tail)) reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (final, tail)) reference := by
  intro initial final
  apply normal_control_reference physical physical.backwardProgram environment store
  rw [Window.Enable.step_step]
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  exact Inversion.Call.clearedNormal_backward (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
    value physical.nontrivial data.low_coprime selected environment.quantum

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
