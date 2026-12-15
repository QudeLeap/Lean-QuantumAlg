/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Character.Support

/-!
# Exact reset character for arbitrary complete input words

The capacity specialization of the character retains every input bit and every
measured outcome. It requires no high-zero assumption. When the encoding covers
the physical basis, the equality holds as a full operator, hence on arbitrary
mixed states entangled with an external reference. This includes words that are
unchanged because an enclosing arithmetic control is inactive.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask NormalizedVector

noncomputable section

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {capacity : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data} {services : ClassicalOracleModel}

private lemma full_word_high_zero (value : Fin (2 ^ capacity)) :
    Character.HighZero capacity value := by
  intro index outside
  exact False.elim ((Nat.not_le_of_gt index.isLt) outside)

/-- The exact full-capacity phase applies also to arbitrary nonzero high input bits. -/
lemma directWordKraus_ket_full (frame : ResultFrame ctx capacity)
    (owned : OwnedTarget ctx capacity) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    (store : Store ctx) (value outcome : Fin (2 ^ capacity)) (state : Data)
    (reads : ∀ index, (word.bit index).get state = value.val.testBit index.val)
    (environment : OracleModel.empty.Interpretation) {Reference : Register}
    (reference : Reference.Index) :
    (frame.directWordKraus (services := services) owned physical sameWires word distinct store
      (frame.directOutcomePath (services := services) physical sameWires word outcome state)
      environment Reference).applyVec
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires state, reference)).vec =
      (invSqrt2 ^ capacity * WalshHadamard.walshSign outcome value) •
        (NormalizedVector.ket (R := Register.prod ctx.register Reference)
          (measuredEncodedBasis physical sameWires
            (resultSetConstant word 0 state), reference)).vec := by
  simpa only [Frame.Field.lowWord_self] using
    frame.directWordKraus_ket_low (services := services)
      owned physical sameWires word distinct sameTargets (Nat.le_refl capacity) store
      value outcome state reads (full_word_high_zero value) environment reference

/-- A complete encoding gives the full physical operator without a support premise on the state.
The character width equals capacity, so no input or measured bit is discarded. -/
lemma directWordKraus_eq_full_character (frame : ResultFrame ctx capacity)
    (owned : OwnedTarget ctx capacity) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    (complete : Function.Surjective encoding.encode)
    (store : Store ctx) (outcome : Fin (2 ^ capacity)) (seed : Data)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    frame.directWordKraus (services := services) owned physical sameWires word distinct store
        (frame.directOutcomePath (services := services) physical sameWires word outcome seed)
        environment Reference =
      lowCharacterKraus physical sameWires word capacity outcome Reference := by
  have onto : Function.Surjective (measuredEncodedBasis physical sameWires) :=
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).surjective.comp
      (physical.basisEquiv.symm.surjective.comp complete)
  apply Matrix.ext
  intro row column
  rcases column with ⟨basis, reference⟩
  obtain ⟨input, rfl⟩ := onto basis
  have actual := frame.directWordKraus_ket_full (services := services)
    owned physical sameWires word distinct sameTargets store
    (inputWord word input) outcome input
    (fun index => (inputWord_testBit word input index).symm) environment reference
  rw [frame.directOutcomePath_input_independent (services := services)
    physical sameWires word distinct outcome input seed] at actual
  have column := congrArg
    (fun vector : HilbertVector (Register.prod ctx.register Reference) => vector row) actual
  rw [HilbertOperator.applyVec_ket] at column
  simp only [PiLp.smul_apply, smul_eq_mul] at column
  refine column.trans ?_
  simpa only [Frame.Field.lowWord_self] using
    (lowCharacterKraus_column physical sameWires word capacity outcome
      Reference input reference row).symm

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
