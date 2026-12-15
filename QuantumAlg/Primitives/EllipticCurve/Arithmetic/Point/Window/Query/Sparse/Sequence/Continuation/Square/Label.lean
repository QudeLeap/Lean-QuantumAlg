/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate

/-!
# Actual seeded Window labels through the live-enable negative square

All clean-copy and arithmetic-flag facts come from the same original seed.
The existing Enable changes no numerical payload. The predicted X value
is the independent finite modular difference, and the output remains the
same enabled seed with Y, flags, address and every extra system retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open Query.Sparse.Source.Word

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

/-- The independently calculated complete-capacity X difference uses the actual digit predicate. -/
def resultWord (input numerator : Fin (2 ^ capacity)) (selected : Bool) : Fin (2 ^ capacity) :=
  if selected then
    ⟨(input.val + Arithmetic.Sparse.modulus params -
        (numerator.val * numerator.val) % Arithmetic.Sparse.modulus params) %
          Arithmetic.Sparse.modulus params,
      (Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)).trans
        ((Arithmetic.Sparse.modulus_lt_capacity params).trans_le
          (Nat.pow_le_pow_right (by decide) physical.within))⟩
  else input

/-- A canonical complete X word remains canonical on either real digit branch. -/
lemma sparse_square_resultWord_lt (input numerator : Fin (2 ^ capacity)) (selected : Bool)
    (inputBound : input.val < Arithmetic.Sparse.modulus params) :
    (resultWord physical input numerator selected).val < Arithmetic.Sparse.modulus params := by
  cases selected with
  | false => exact inputBound
  | true => exact Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)

/-- The real Enable retains each full payload from the very same seeded label. -/
lemma sparse_square_enabled_seed_port (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) (port : WordPort) :
    port.value (Enable.step capacity physical.stream physical.width physical.widthBound
      (Seed.seeded physical input numerator flags (address, 0))).1 =
      match port with
      | .work1 => 0
      | .work2 => input
      | .numerator => numerator := by
  refine (enable_port_value capacity physical.stream port physical.width physical.widthBound
    (Seed.seeded physical input numerator flags (address, 0))).trans ?_
  cases port with
  | work1 =>
      exact Inversion.Normal.Readout.seeded_work1_zero
        (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator flags
  | work2 =>
      exact Inversion.Normal.Readout.seeded_work2
        (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator flags
  | numerator =>
      exact Inversion.Normal.Readout.seeded_numerator
        (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator flags

include physical in
/-- The actual live E bit is disjoint from every original arithmetic flag. -/
private lemma enable_arithmetic_ne (index : Fin 3) :
    (Enable.outputBit capacity).wire ≠
      (pointBit capacity (arithmeticFlag capacity index)).wire := by
  rw [← Call.Phase.Enable.window_flag capacity
    (Call.Phase.Enable.capacity_pos params physical.within)]
  intro same
  apply Call.Phase.Enable.arithmeticFlag_ne capacity
    (Call.Phase.Enable.capacity_pos params physical.within) index
  apply Fin.ext
  simpa only [pointBit_wire] using congrArg Fin.val same

/-- The actual seed and Enable internally provide all three clean arithmetic flags. -/
lemma sparse_square_enabled_seed_clean (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) (index : Fin 3) :
    (arithmeticFlag capacity index).get
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical input numerator flags (address, 0))).1 = false := by
  have retained := Enable.step_other capacity physical.stream physical.width physical.widthBound
    (pointBit capacity (arithmeticFlag capacity index)) (enable_arithmetic_ne physical index)
    (Seed.seeded physical input numerator flags (address, 0))
  exact retained.trans (Inversion.Normal.Readout.seeded_arithmeticFlags
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
      input numerator flags index)

/-- The same original zero A word supplies the paid copy workspace after Enable. -/
lemma sparse_square_enabled_seed_copy (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) :
    ports.multiplier.fieldValue (Arithmetic.Sparse.width params)
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical input numerator flags (address, 0))).1 =
      Arithmetic.Sparse.Horner.zeroWord params := by
  have read := sparse_square_enabled_seed_port physical input numerator flags address .work1
  change Frame.Field.lowWord (Arithmetic.Sparse.width params)
    (WordPort.work1.value _) = _
  rw [read]
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (Frame.Field.lowWord_testBit (Arithmetic.Sparse.width params)
    (0 : Fin (2 ^ capacity)) index).trans (by rfl)

/-- The same enabled full source supplies the real canonical selected Y field. -/
lemma sparse_square_enabled_seed_source (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    Arithmetic.Sparse.Canonical params
      ((Placement.layout physical.within ports).grouping
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (Seed.seeded physical input numerator flags (address, 0))).1).1.1.1.1 := by
  rw [Placement.grouping_source]
  change (ports.source.fieldValue (Arithmetic.Sparse.width params) _).val < _
  have read := sparse_square_enabled_seed_port physical input numerator flags address .numerator
  have bounded : (WordPort.numerator.value
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical input numerator flags (address, 0))).1).val <
          2 ^ Arithmetic.Sparse.width params :=
    (congrArg Fin.val read).trans_lt
      (numeratorBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
  exact (fieldValue_eq_full (Arithmetic.Sparse.width params) .numerator _ bounded).trans_lt
    ((congrArg Fin.val read).trans_lt numeratorBound)

/-- The same enabled full accumulator supplies the real canonical selected X field. -/
lemma sparse_square_enabled_seed_target (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params) :
    Arithmetic.Sparse.Canonical params
      ((Placement.layout physical.within ports).grouping
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (Seed.seeded physical input numerator flags (address, 0))).1).1.1.1.2 := by
  rw [Placement.grouping_target]
  change (ports.target.fieldValue (Arithmetic.Sparse.width params) _).val < _
  have read := sparse_square_enabled_seed_port physical input numerator flags address .work2
  have bounded : (WordPort.work2.value
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical input numerator flags (address, 0))).1).val <
          2 ^ Arithmetic.Sparse.width params :=
    (congrArg Fin.val read).trans_lt
      (inputBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
  exact (fieldValue_eq_full (Arithmetic.Sparse.width params) .work2 _ bounded).trans_lt
    ((congrArg Fin.val read).trans_lt inputBound)

/-- The retained control is the same physical E read on an arbitrary original point label. -/
private lemma outer_actual (state : Frame.Raw capacity) :
    (outer physical).get ((Placement.layout physical.within ports).grouping state).2.2 =
      (Call.Phase.Enable.flag capacity
        (Call.Phase.Enable.capacity_pos params physical.within)).get state :=
  Placement.retainedPort_get physical.within ports _ _ state

private lemma square_seed_output_zero (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) :
    (Enable.outputBit capacity).get (Seed.seeded physical input numerator flags (address, 0)) =
      false := by
  let initial := Seed.seeded physical input numerator flags (address, 0)
  have positive := Call.Phase.Enable.capacity_pos params physical.within
  have lens := Call.Phase.Enable.window_flag capacity positive
  have zero := Inversion.Normal.Readout.seeded_address_zero
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator flags
    ⟨1, by
      have sized := Nat.size_pos.mpr positive
      change 1 < capacity.size + 1
      omega⟩
  exact (congrArg (fun observed : EncodedBit (encoding capacity) => observed.get initial)
    lens.symm).trans zero

private lemma square_retained_window_output (state : Raw capacity) :
    (outer physical).get ((Placement.layout physical.within ports).grouping state.1).2.2 =
      (Enable.outputBit capacity).get state := by
  have lens := Call.Phase.Enable.window_flag capacity
    (Call.Phase.Enable.capacity_pos params physical.within)
  exact (outer_actual physical state.1).trans
    (congrArg (fun observed : EncodedBit (encoding capacity) => observed.get state) lens)

/-- The same physical retained control is exactly the actual whole-digit predicate. -/
lemma sparse_square_enabled_seed_live (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) :
    (outer physical).get
      ((Placement.layout physical.within ports).grouping
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (Seed.seeded physical input numerator flags (address, 0))).1).2.2 =
      Control.digitEnabled capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical input numerator flags (address, 0)) := by
  let initial := Seed.seeded physical input numerator flags (address, 0)
  let enabled := Enable.step capacity physical.stream physical.width physical.widthBound initial
  have zero := square_seed_output_zero physical input numerator flags address
  have active := Enable.step_output_of_zero capacity physical.stream physical.width
    physical.widthBound initial zero
  exact (square_retained_window_output physical enabled).trans active

/-- The actual enabled seed supplies all square preconditions and preserves Reference. -/
lemma sparse_square_enabled_seed_native_reference {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    {Reference : Register} (reference : Reference.Index) :
    let initial := Enable.step capacity physical.stream physical.width physical.widthBound
      (Seed.seeded physical input numerator flags (address, 0))
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.nativeOperator (program physical) environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (windowReferenceVector physical initial reference) =
      windowReferenceVector physical (step physical initial) reference := by
  intro initial
  exact sparse_window_square_native_reference physical environment store initial
    (sparse_square_enabled_seed_clean physical input numerator flags address)
    (sparse_square_enabled_seed_copy physical input numerator flags address)
    (sparse_square_enabled_seed_source physical input numerator flags address numeratorBound)
    (sparse_square_enabled_seed_target physical input numerator flags address inputBound) reference

end
end Query.Sparse.SubtractSquare
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
