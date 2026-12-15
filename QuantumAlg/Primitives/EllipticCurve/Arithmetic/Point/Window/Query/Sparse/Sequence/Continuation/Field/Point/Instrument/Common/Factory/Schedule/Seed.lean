/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Digit

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core

/-! # Actual resident Seed columns on arbitrary full labels, including nonblank work -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

namespace Query.Sparse.Source

/-- The real intrinsic initializer acts on every complete source label. -/
private lemma actual_intrinsic_seed_all_inputs (width : Nat) (positive : 0 < width.size)
    (tail : BitVec 3) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (ControlledResidentFrame.encoding width)
      (ControlledResidentSeed.program width positive tail) environment
      ((ControlledResidentFrame.layout width).step
        (ControlledResidentSeed.groupedStep width positive tail)) := by
  exact (ControlledResidentFrame.layout width).place_realizes
    (ControlledResidentSeed.groupedProgram_realizes width positive tail environment)

/-- All three original flags survive without any blank-work or good-sector premise. -/
private lemma actual_intrinsic_seed_all_flags (width : Nat) (positive : 0 < width.size)
    (tail : BitVec 3) (state : ControlledResidentFrame.Data width) :
    ((ControlledResidentFrame.layout width).step
      (ControlledResidentSeed.groupedStep width positive tail) state).2 = state.2 := by
  simp only [EncodedBit.FullPlacement.step, ControlledResidentFrame.layout_reassemble,
    ControlledResidentFrame.layout_grouping, ControlledResidentSeed.groupedStep,
    ControlledResidentFrame.reassemble]

/-- The actual capacity-placed Seed has its complete column on every original input label. -/
private lemma actual_capacity_seed_all_inputs (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (nontrivial : 1 < modulus)
    (environment : OracleModel.empty.Interpretation)
    (state : ControlledResidentFrame.Data capacity) :
    (Inversion.Normal.Readout.seedProgram modulus capacity within nontrivial).applyNormalized
        environment (ControlledResidentWidthPlacement.ket capacity state) =
      ControlledResidentWidthPlacement.ket capacity
        (ControlledResidentWidthPlacement.assemble within
          ((ControlledResidentFrame.layout modulus.size).step
            (ControlledResidentSeed.groupedStep modulus.size
              (Inversion.Normal.Readout.length_positive modulus nontrivial)
              (ControlledResidentSeed.tail modulus))
            (ControlledResidentWidthPlacement.source within state))
          (ControlledResidentWidthPlacement.complement within state)) := by
  unfold Inversion.Normal.Readout.seedProgram
  apply ControlledResidentWidthPlacement.apply_at_source
  exact (actual_intrinsic_seed_all_inputs modulus.size
    (Inversion.Normal.Readout.length_positive modulus nontrivial)
    (ControlledResidentSeed.tail modulus) environment).apply_encoded_ket _

/-- Capacity placement retains the same arbitrary C/N/W tuple of the actual input. -/
private lemma actual_capacity_seed_all_flags (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (nontrivial : 1 < modulus)
    (state : ControlledResidentFrame.Data capacity) :
    (ControlledResidentWidthPlacement.assemble within
      ((ControlledResidentFrame.layout modulus.size).step
        (ControlledResidentSeed.groupedStep modulus.size
          (Inversion.Normal.Readout.length_positive modulus nontrivial)
          (ControlledResidentSeed.tail modulus))
        (ControlledResidentWidthPlacement.source within state))
      (ControlledResidentWidthPlacement.complement within state)).2 = state.2 := by
  let next := (ControlledResidentFrame.layout modulus.size).step
    (ControlledResidentSeed.groupedStep modulus.size
      (Inversion.Normal.Readout.length_positive modulus nontrivial)
      (ControlledResidentSeed.tail modulus))
    (ControlledResidentWidthPlacement.source within state)
  have selected := congrArg
    (fun value : ControlledResidentFrame.Data modulus.size ×
      ControlledResidentWidthPlacement.Complement within => value.1.2)
    ((ControlledResidentWidthPlacement.full within).grouping.apply_symm_apply
      (next, ControlledResidentWidthPlacement.complement within state))
  exact ((ControlledResidentWidthPlacement.source_flags_actual within _).symm.trans selected).trans
    ((actual_intrinsic_seed_all_flags modulus.size
      (Inversion.Normal.Readout.length_positive modulus nontrivial)
      (ControlledResidentSeed.tail modulus)
      (ControlledResidentWidthPlacement.source within state)).trans
      (ControlledResidentWidthPlacement.source_flags_actual within state))

/-- Complete label action of the same capacity Seed and original Window suffix. -/
private def actualWindowSeedStep {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (state : Raw capacity) : Raw capacity :=
  (ControlledResidentWidthPlacement.assemble physical.inversionWithin
    ((ControlledResidentFrame.layout (Arithmetic.Sparse.modulus params).size).step
      (ControlledResidentSeed.groupedStep (Arithmetic.Sparse.modulus params).size
        (Inversion.Normal.Readout.length_positive _ physical.nontrivial)
        (ControlledResidentSeed.tail (Arithmetic.Sparse.modulus params)))
      (ControlledResidentWidthPlacement.source physical.inversionWithin state.1))
    (ControlledResidentWidthPlacement.complement physical.inversionWithin state.1), state.2)

/-- The real suffix program preserves the entire original address and selector complement. -/
private lemma actual_window_seed_all_inputs {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : OracleModel.empty.Interpretation) (state : Raw capacity) :
    (Seed.program physical).applyNormalized environment (Call.Phase.Window.ket state) =
      Call.Phase.Window.ket (actualWindowSeedStep physical state) := by
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity))
  exact actual_capacity_seed_all_inputs (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial environment state.1

private lemma actual_window_seed_all_flags {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (state : Raw capacity) :
    (actualWindowSeedStep physical state).1.2 = state.1.2 :=
  actual_capacity_seed_all_flags (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial state.1

private lemma actual_window_seed_all_suffix {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (state : Raw capacity) :
    (actualWindowSeedStep physical state).2 = state.2 := rfl

/-- Same actual ordered wires and arbitrary external Reference carry every complete column. -/
private lemma actual_window_seed_all_reference {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : OracleModel.empty.Interpretation) (state : Raw capacity)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor ((Seed.native physical).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (Seed.basis physical state, reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (Seed.basis physical (actualWindowSeedStep physical state), reference)).vec :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    (Seed.program physical) environment state (actualWindowSeedStep physical state)
    (actual_window_seed_all_inputs physical environment state) reference

/-- The complete existing encoding and ordered-wire equivalences cover every native basis. -/
private lemma actual_window_seed_basis_surjective {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) :
    Function.Surjective (Seed.basis physical) :=
  (Execution.basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires).surjective.comp
    ((QubitLayout.canonical _).basisEquiv.symm.surjective.comp (encoding_surjective capacity))

/-- Every original digit lens is unchanged on all actual Seed output labels. -/
private lemma actual_window_seed_digit_get {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (state : Raw capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (index : Fin (width + 1)) :
    (digitBit capacity stream width bounded index).get (actualWindowSeedStep physical state) =
      (digitBit capacity stream width bounded index).get state := by
  refine Fin.cases ?_ (fun bit => ?_) index
  · change (streamBit capacity stream).get (actualWindowSeedStep physical state) =
      (streamBit capacity stream).get state
    unfold streamBit
    split_ifs
    · rw [pointBit_get, pointBit_get, Frame.pointControlBit_get, Frame.pointControlBit_get]
      exact congrArg Prod.fst (actual_window_seed_all_flags physical state)
    · rw [pointBit_get, pointBit_get, Frame.workBit_get, Frame.workBit_get]
      exact congrArg (fun flags : Frame.Controls => flags.2.2)
        (actual_window_seed_all_flags physical state)
  · rfl

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
