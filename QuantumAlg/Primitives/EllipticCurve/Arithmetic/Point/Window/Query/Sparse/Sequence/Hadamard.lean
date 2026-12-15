/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Digit.Seed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard.Source
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native.Sequence

/-!
# Original seed and digit Hadamards on the same complete Window bank

The actual H instruction changes only the selected stream/address labels.
Every full seeded arithmetic coordinate, the normal flag and the complete
suffix are retained. The once-paid seed and H retain arbitrary Reference,
Store, service state and history through their actual native records.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

private lemma after_ket_column {R : Register} (first second : HilbertOperator R)
    (initial seeded : R.Index)
    (actual : first.applyVec (NormalizedVector.ket initial).vec =
      (NormalizedVector.ket seeded).vec) (row : R.Index) :
    (second * first) row initial = second row seeded := by
  have acted := congrArg (fun vector : HilbertVector R => second.applyVec vector) actual
  rw [← HilbertOperator.mul_applyVec] at acted
  have entry := congrArg (fun vector : HilbertVector R => vector row) acted
  simpa only [HilbertOperator.applyVec_ket] using entry

lemma digitH_seed_label {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (modulus : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (suffix : Extra capacity) (value : ctx.register.Index)
    (nonzero : (Query.Sparse.Sequence.digitH same stream width bounded).matrix
      environment value
      (basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout same
        ((QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
          ((encoding capacity).encode
            (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
              (address, suffix))))) ≠ 0) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      value = basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout same
        ((QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
          ((encoding capacity).encode
            (Inversion.Normal.Readout.seeded modulus capacity within input numerator nextFlags,
              (nextAddress, suffix)))) ∧ nextFlags.2.1 = flags.2.1 := by
  let physical := QubitLayout.canonical (encoding capacity).width
  let coordinates := basisOfEqualWires physical.toQuantum ctx.quantumLayout same
  let target := (Enable.layout capacity stream width bounded).source
  let initial : Raw capacity :=
    (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
      (address, suffix))
  have complement := placed_h_complement physical same target
    (Enable.layout capacity stream width bounded).source_injective environment initial value nonzero
  obtain ⟨digit, rebuilt⟩ := complete_word_basis physical target
    (Enable.layout capacity stream width bounded).source_injective initial
    (coordinates.symm value) complement
  obtain ⟨nextFlags, nextAddress, seeded, normal⟩ := digit_set_seed
    modulus capacity within stream width bounded input numerator flags address suffix digit
  refine ⟨nextFlags, nextAddress, ?_, normal⟩
  have raw : coordinates.symm value =
      physical.basisEquiv.symm ((encoding capacity).encode
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator nextFlags,
          (nextAddress, suffix))) := rebuilt.symm.trans (congrArg
    (fun state : Raw capacity => physical.basisEquiv.symm ((encoding capacity).encode state))
      seeded)
  exact (coordinates.apply_symm_apply value).symm.trans (congrArg coordinates raw)

lemma seed_digitH_reference_column {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) {Reference : Register} (reference : Reference.Index)
    (row : (ctx.register.prod Reference).Index) :
    ((UnitaryOperator.prodTensor
      ((Query.Sparse.Sequence.digitH physical.sameWires stream width bounded).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      (UnitaryOperator.prodTensor ((Query.Sparse.Seed.native physical).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)))
      row (Query.Sparse.Seed.basis physical
        (Query.Sparse.Seed.blank input numerator flags tail), reference) =
      UnitaryOperator.prodTensor
        ((Query.Sparse.Sequence.digitH physical.sameWires stream width bounded).matrix environment)
        (1 : UnitaryOperator Reference) row
        (Query.Sparse.Seed.basis physical
          (Query.Sparse.Seed.seeded physical input numerator flags tail), reference) :=
  after_ket_column _ _ _ _
    (Query.Sparse.Seed.native_blank_reference physical environment
      input numerator flags tail reference) row

lemma seed_digitH_reference_label {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) {Reference : Register} (reference : Reference.Index)
    (row : (ctx.register.prod Reference).Index)
    (nonzero : ((UnitaryOperator.prodTensor
      ((Query.Sparse.Sequence.digitH physical.sameWires stream width bounded).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      (UnitaryOperator.prodTensor ((Query.Sparse.Seed.native physical).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)))
      row (Query.Sparse.Seed.basis physical
        (Query.Sparse.Seed.blank input numerator flags tail), reference) ≠ 0) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      row = (Query.Sparse.Seed.basis physical
        (Query.Sparse.Seed.seeded physical input numerator nextFlags (nextAddress, tail.2)),
          reference) ∧ nextFlags.2.1 = flags.2.1 := by
  rw [seed_digitH_reference_column, UnitaryOperator.unitaryOperator_prodTensor_apply] at nonzero
  have selected := (mul_ne_zero_iff.mp nonzero).1
  have retained := (mul_ne_zero_iff.mp nonzero).2
  have sameReference : row.2 = reference := by
    classical
    by_contra different
    apply retained
    change (1 : HilbertOperator Reference) row.2 reference = 0
    simp [different]
  obtain ⟨nextFlags, nextAddress, label, normal⟩ := digitH_seed_label
    physical.sameWires stream width bounded environment (Arithmetic.Sparse.modulus params)
    physical.inversionWithin input numerator flags tail.1 tail.2 row.1 selected
  exact ⟨nextFlags, nextAddress, Prod.ext label sameReference, normal⟩

lemma seed_digitH_hasRecord {services : ClassicalOracleModel}
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment) :
    let hadamard := Query.Sparse.Sequence.digitH physical.sameWires stream width bounded
    let hcode := Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) hadamard
    MeasuredUncompute.Recompute.Hybrid.HasRecord
      ((Query.Sparse.Seed.code (services := services) physical).seq hcode)
      (Circuit.sequenceStoreRecord (Query.Sparse.Seed.code physical) hcode
        (Query.Sparse.Seed.record physical)
        (MeasuredUncompute.Recompute.Hybrid.nativeRecord hadamard))
      (fun _ => hadamard.matrix environment.quantum *
        (Query.Sparse.Seed.native physical).matrix environment.quantum) environment :=
  MeasuredUncompute.Recompute.Hybrid.native_pair_hasRecord (Query.Sparse.Seed.native physical)
    (Query.Sparse.Sequence.digitH physical.sameWires stream width bounded) environment

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
