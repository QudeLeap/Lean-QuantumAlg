/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Character
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Outcome
import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-!
# Full retained density blocks on a low-field input support

A complete measured outcome determines the same actual measurement path for
every input value. On encoded inputs with zero high word bits, its exact Kraus
columns carry the low-field Walsh character and the full-capacity normalization.
The corresponding density equations preserve every external reference entry
and every original classical overwrite fiber, including zero total mass.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask NormalizedVector
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {capacity : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data} {services : ClassicalOracleModel}

/-- Read the complete little-endian value of the encoded physical word. -/
def inputWord (word : EncodedBit.Word encoding capacity) (state : Data) : Fin (2 ^ capacity) :=
  ⟨Nat.ofBits (fun index => (word.bit index).get state), Nat.ofBits_lt_two_pow _⟩

lemma inputWord_testBit (word : EncodedBit.Word encoding capacity) (state : Data)
    (index : Fin capacity) :
    (inputWord word state).val.testBit index.val = (word.bit index).get state :=
  Nat.testBit_ofBits_lt _ index.val index.isLt

/-- One full physical outcome has one actual measurement path, independently of the input. -/
lemma directOutcomePath_input_independent (frame : ResultFrame ctx capacity)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (outcome : Fin (2 ^ capacity)) (first second : Data) :
    frame.directOutcomePath (services := services) physical sameWires word outcome first =
      frame.directOutcomePath (services := services) physical sameWires word outcome second := by
  apply (resultBasisPath_eq_iff (oracles := .empty) (services := services)
    physical sameWires word frame.output _ _).mpr
  intro index
  rw [encodedPhysicalBit, encodedPhysicalBit,
    resultSetConstant_get word distinct outcome first index,
    resultSetConstant_get word distinct outcome second index]

private lemma encodedJoint_injective (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (Reference : Register) :
    Function.Injective (fun input : Data × Reference.Index =>
      (measuredEncodedBasis physical sameWires input.1, input.2)) := by
  intro first second same
  apply Prod.ext
  · apply encoding.encode_injective
    apply physical.basisEquiv.symm.injective
    apply (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).injective
    exact congrArg Prod.fst same
  · exact congrArg (fun pair : ctx.register.Index × Reference.Index => pair.2) same

/-- Local support consists of encoded values whose high physical word bits are zero. -/
def LowEncodedBasis (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity) (fieldWidth : Nat) (basis : ctx.register.Index) :
    Prop :=
  ∃ state : Data, measuredEncodedBasis physical sameWires state = basis ∧
    Character.HighZero fieldWidth (inputWord word state)

/-- Exact low-field columns, extended by zero outside the encoded basis image. -/
def lowCharacterKraus (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity) (fieldWidth : Nat)
    (outcome : Fin (2 ^ capacity)) (Reference : Register) :
    HilbertOperator (Register.prod ctx.register Reference) :=
  fun row => Function.extend
    (fun input : Data × Reference.Index =>
      (measuredEncodedBasis physical sameWires input.1, input.2))
    (fun input =>
      (invSqrt2 ^ capacity * WalshHadamard.walshSign
        (Frame.Field.lowWord fieldWidth outcome)
        (Frame.Field.lowWord fieldWidth (inputWord word input.1))) *
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires (resultSetConstant word 0 input.1),
          input.2)).vec row)
    (fun _ => 0)

private lemma lowCharacterKraus_column (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity) (fieldWidth : Nat)
    (outcome : Fin (2 ^ capacity)) (Reference : Register) (state : Data)
    (reference : Reference.Index) (row : (Register.prod ctx.register Reference).Index) :
    lowCharacterKraus physical sameWires word fieldWidth outcome Reference row
        (measuredEncodedBasis physical sameWires state, reference) =
      (invSqrt2 ^ capacity * WalshHadamard.walshSign
        (Frame.Field.lowWord fieldWidth outcome)
        (Frame.Field.lowWord fieldWidth (inputWord word state))) *
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires (resultSetConstant word 0 state),
          reference)).vec row :=
  (encodedJoint_injective physical sameWires Reference).extend_apply _ _ (state, reference)

/-- Every full outcome has the same exact low-field conjugation on arbitrary supported density. -/
lemma directWordKraus_density_low (frame : ResultFrame ctx capacity)
    (owned : OwnedTarget ctx capacity) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    {fieldWidth : Nat} (within : fieldWidth ≤ capacity) (store : Store ctx)
    (outcome : Fin (2 ^ capacity)) (seed : Data)
    (environment : OracleModel.empty.Interpretation) {Reference : Register}
    (state : DensityOperator (Register.prod ctx.register Reference))
    (support : ∀ basis, ¬LowEncodedBasis physical sameWires word fieldWidth basis →
      state.marginalLeft.matrix basis basis = 0) :
    frame.directWordKraus (services := services) owned physical sameWires word distinct store
        (frame.directOutcomePath (services := services) physical sameWires word outcome seed)
        environment Reference * state.matrix *
      (frame.directWordKraus (services := services) owned physical sameWires word distinct store
        (frame.directOutcomePath (services := services) physical sameWires word outcome seed)
        environment Reference).conjTranspose =
      lowCharacterKraus physical sameWires word fieldWidth outcome Reference * state.matrix *
        (lowCharacterKraus physical sameWires word fieldWidth outcome Reference).conjTranspose := by
  apply DensityOperator.conjugation_eq_on_basis_support state
    (fun basis => LowEncodedBasis physical sameWires word fieldWidth basis.1)
  · intro basis absent
    exact DensityOperator.joint_diagonal_zero_of_marginal_diagonal_zero state basis.1
      (support basis.1 absent) basis.2
  · rintro ⟨basis, reference⟩ ⟨input, rfl, high⟩ row
    have actual := frame.directWordKraus_ket_low (services := services)
      owned physical sameWires word distinct sameTargets within store
      (inputWord word input) outcome input
      (fun index => (inputWord_testBit word input index).symm) high environment reference
    rw [frame.directOutcomePath_input_independent (services := services)
      physical sameWires word distinct outcome input seed] at actual
    have column := congrArg
      (fun vector : HilbertVector (Register.prod ctx.register Reference) => vector row) actual
    rw [HilbertOperator.applyVec_ket] at column
    simp only [PiLp.smul_apply, smul_eq_mul] at column
    exact column.trans (lowCharacterKraus_column physical sameWires word fieldWidth outcome
      Reference input reference row).symm

/-- A named complete outcome retains every original Store, hidden-state and history fiber. -/
lemma directReset_block_matrix_low (frame : ResultFrame ctx capacity)
    (owned : OwnedTarget ctx capacity) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    {fieldWidth : Nat} (within : fieldWidth ≤ capacity)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (support : ∀ original basis,
      ¬LowEncodedBasis physical sameWires word fieldWidth basis →
        (state.block original).marginalLeft.matrix basis basis = 0)
    (outcome : Fin (2 ^ capacity)) (seed : Data)
    (selected : Store ctx × (services.HiddenState × History))
    (row column : (Register.prod ctx.register Reference).Index) :
    (((frame.directReset (oracles := .empty) (services := services)
        owned physical sameWires word distinct).execute environment Reference
      state).block (frame.directWordRecord (oracles := .empty) (services := services)
        owned physical sameWires word distinct selected
        (frame.directOutcomePath (services := services)
          physical sameWires word outcome seed))).matrix row column =
      ∑ original : Store ctx × (services.HiddenState × History),
        if frame.directWordRecord (oracles := .empty) (services := services)
            owned physical sameWires word distinct original
            (frame.directOutcomePath (services := services)
              physical sameWires word outcome seed) =
          frame.directWordRecord (oracles := .empty) (services := services)
            owned physical sameWires word distinct selected
            (frame.directOutcomePath (services := services)
              physical sameWires word outcome seed) then
          (lowCharacterKraus physical sameWires word fieldWidth outcome Reference *
            (state.block original).matrix *
            (lowCharacterKraus physical sameWires word fieldWidth outcome Reference).conjTranspose)
              row column
        else 0 := by
  classical
  rw [frame.directReset_block_matrix (oracles := .empty) (services := services)]
  apply Finset.sum_congr rfl
  intro original _
  rw [Finset.sum_eq_single
    (frame.directOutcomePath (services := services) physical sameWires word outcome seed)]
  · split_ifs
    · exact congrArg (fun matrix : HilbertOperator (Register.prod ctx.register Reference) =>
        matrix row column)
        (frame.directWordKraus_density_low (services := services)
          owned physical sameWires word distinct sameTargets
          within original.1 outcome seed environment.quantum (state.block original)
          (support original))
    · rfl
  · intro path _ different
    apply ite_eq_right
    intro same
    apply different
    exact congrArg (fun record => record.2.2.2.2.1) same
  · intro absent
    exact False.elim (absent (Finset.mem_univ _))

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
