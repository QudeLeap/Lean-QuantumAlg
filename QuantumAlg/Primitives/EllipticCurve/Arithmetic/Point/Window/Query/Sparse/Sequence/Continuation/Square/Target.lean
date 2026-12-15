/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Label

/-!
# The complete real square target equals its independent modular prediction

The actual low-field action preserves all higher capacity systems. Its
canonical complete-word read is the independent X minus Y-squared value.
The full physical setter then changes precisely one parameter of the same
original enabled seed, including its retained flags and external suffix.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open Query.Sparse.Source.Word

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

private lemma result_value (input numerator : Fin (2 ^ capacity)) (selected : Bool) :
    (resultWord physical input numerator selected).val =
      if selected then
        (input.val + Arithmetic.Sparse.modulus params -
          (numerator.val * numerator.val) % Arithmetic.Sparse.modulus params) %
            Arithmetic.Sparse.modulus params
      else input.val := by
  cases selected <;> rfl

/-- Actual selected field values are the same canonical complete payload values. -/
lemma sparse_square_value_full (state : Raw capacity)
    (sourceBound : (ports.source.value state.1).val < Arithmetic.Sparse.modulus params)
    (targetBound : (ports.target.value state.1).val < Arithmetic.Sparse.modulus params) :
    (value physical state).val =
      (resultWord physical (ports.target.value state.1) (ports.source.value state.1)
        ((outer physical).get ((Placement.layout physical.within ports).grouping
          state.1).2.2)).val := by
  have actual := Point.Native.SparseAccumulate.Square.point_sparse_square_difference_full_value
    params physical.within ports state.1
    ((outer physical).get ((Placement.layout physical.within ports).grouping state.1).2.2)
    sourceBound targetBound
  exact actual.trans (result_value physical _ _ _).symm


private abbrev squareOriginalTarget (state : Raw capacity) :=
  resultWord physical (ports.target.value state.1) (ports.source.value state.1)
    ((outer physical).get ((Placement.layout physical.within ports).grouping state.1).2.2)

private abbrev squareFieldPayload (state : Raw capacity) :=
  resultSetConstant (fieldTarget physical.within ports) (value physical state) state.1

private lemma square_field_word_after_update (state : Raw capacity)
    (sourceBound : (ports.source.value state.1).val < Arithmetic.Sparse.modulus params)
    (targetBound : (ports.target.value state.1).val < Arithmetic.Sparse.modulus params) :
    ports.target.value (squareFieldPayload physical state) = squareOriginalTarget physical state :=
  Fin.ext ((Point.Native.SparseAccumulate.Square.point_sparse_square_field_full_value
    params physical.within ports (value physical state) state.1
    (targetBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))).trans
      (sparse_square_value_full physical state sourceBound targetBound))

private lemma square_field_full_setter (state : Raw capacity)
    (sourceBound : (ports.source.value state.1).val < Arithmetic.Sparse.modulus params)
    (targetBound : (ports.target.value state.1).val < Arithmetic.Sparse.modulus params) :
    resultSetConstant (fullTarget capacity ports.target)
      (squareOriginalTarget physical state) state.1 = squareFieldPayload physical state := by
  have read := square_field_word_after_update physical state sourceBound targetBound
  have actual := Point.Native.SparseAccumulate.Square.point_sparse_square_field_full_setter
    params physical.within ports (value physical state) state.1
  exact (congrArg (fun word => resultSetConstant (fullTarget capacity ports.target) word state.1)
    read.symm).trans actual

/-- The actual field action is exactly a complete original X-word setter, with its full suffix. -/
lemma sparse_square_step_full_set (state : Raw capacity)
    (sourceBound : (ports.source.value state.1).val < Arithmetic.Sparse.modulus params)
    (targetBound : (ports.target.value state.1).val < Arithmetic.Sparse.modulus params) :
    step physical state =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work2)
        (resultWord physical (ports.target.value state.1) (ports.source.value state.1)
          ((outer physical).get ((Placement.layout physical.within ports).grouping
            state.1).2.2)) state := by
  rw [Inversion.Normal.Readout.window_setWord]
  exact Prod.ext (square_field_full_setter physical state sourceBound targetBound).symm rfl

/-- Actual full X/Y reads identify the independent result of the same physical field update. -/
lemma sparse_square_step_full_reads (state : Raw capacity)
    (input numerator : Fin (2 ^ capacity)) (selected : Bool)
    (sourceRead : ports.source.value state.1 = numerator)
    (targetRead : ports.target.value state.1 = input)
    (live : (outer physical).get
      ((Placement.layout physical.within ports).grouping state.1).2.2 = selected)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    step physical state = resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work2)
      (resultWord physical input numerator selected) state := by
  have sourceBound : (ports.source.value state.1).val < Arithmetic.Sparse.modulus params :=
    (congrArg Fin.val sourceRead).trans_lt numeratorBound
  have targetBound : (ports.target.value state.1).val < Arithmetic.Sparse.modulus params :=
    (congrArg Fin.val targetRead).trans_lt inputBound
  have actual := sparse_square_step_full_set physical state sourceBound targetBound
  rw [sourceRead, targetRead, live] at actual
  exact actual

/-- A complete original X setter commutes through the actual Enable and changes one seed value. -/
lemma sparse_square_enabled_seed_set (input numerator value : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work2) value
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical input numerator flags (address, 0))) =
      Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical value numerator flags (address, 0)) := by
  have commuted := Control.toggle_set_payload capacity
    (Call.Phase.Enable.capacity_pos params physical.within) .work2
    physical.stream physical.width physical.widthBound value
    (Seed.seeded physical input numerator flags (address, 0))
  dsimp only [Control.payload] at commuted
  refine commuted.symm.trans ?_
  exact congrArg (Enable.step capacity physical.stream physical.width physical.widthBound)
    (Inversion.Normal.Readout.seeded_window_setWork2
      (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator flags
      value (address, 0))

/-- The real live-enable output is the same complete seed at the independent modular difference. -/
lemma sparse_square_enabled_seed_step (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    let initial := Seed.seeded physical input numerator flags (address, 0)
    let selected := Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound initial
    step physical (Enable.step capacity physical.stream physical.width physical.widthBound
      initial) =
      Enable.step capacity physical.stream physical.width physical.widthBound
        (Seed.seeded physical (resultWord physical input numerator selected)
          numerator flags (address, 0)) := by
  intro initial selected
  let enabled := Enable.step capacity physical.stream physical.width physical.widthBound initial
  have sourceRead := sparse_square_enabled_seed_port physical input numerator flags address
    .numerator
  have targetRead := sparse_square_enabled_seed_port physical input numerator flags address .work2
  change ports.source.value enabled.1 = numerator at sourceRead
  change ports.target.value enabled.1 = input at targetRead
  have live := sparse_square_enabled_seed_live physical input numerator flags address
  change (outer physical).get
    ((Placement.layout physical.within ports).grouping enabled.1).2.2 = selected at live
  have actual := sparse_square_step_full_reads physical enabled input numerator selected
    sourceRead targetRead live inputBound numeratorBound
  exact actual.trans (sparse_square_enabled_seed_set physical input numerator
    (resultWord physical input numerator selected) flags address)

end
end Query.Sparse.SubtractSquare
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
