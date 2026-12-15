/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate

/-! # The actual fourth query retains its complete window and changes only its target -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Sequence

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

private lemma exceptional_selected_fullWord_set (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (occurrence : Fin 6)
    (special : occurrence.val = 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state.1 = false)
    (sourceCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping state.1
      ((enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(normal params within (QueryColumns.assignment occurrence)).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping state.1
      ((enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(normal params within (QueryColumns.assignment occurrence)).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    let ports := QueryColumns.assignment occurrence
    let value := ports.target.value (exceptionalStep params within ports state.1)
    (selectedStep params within occurrence state.1, state.2) =
      resultSetConstant (resultWord (Nat.le_refl capacity) ports.target) value state := by
  intro ports value
  have point := Source.Word.exceptional_full_setter params within ports state.1
    clean sourceCanonical targetCanonical
  have choice : (if occurrence.val = 3 then exceptionalStep params within ports
      else ordinaryStep params within ports) =
        (exceptionalStep params within ports : Frame.Raw capacity → Frame.Raw capacity) :=
    ite_eq_left special
  have selected : selectedStep params within occurrence state.1 =
      exceptionalStep params within ports state.1 := congrFun choice state.1
  exact (congrArg (fun point : Frame.Raw capacity => (point, state.2))
    (selected.trans point)).trans
      (Inversion.Normal.Readout.window_setWord ports.target value state.1 state.2).symm

lemma exceptional_body_fullWord_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (occurrence : Fin 6) (special : occurrence.val = 3)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3,
      (arithmeticFlag capacity index).get (preparedPoint stream width bounded state) = false)
    (sourceCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping (preparedPoint stream width bounded state)
      ((enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(normal params within (QueryColumns.assignment occurrence)).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping (preparedPoint stream width bounded state)
      ((enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(normal params within (QueryColumns.assignment occurrence)).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    bodyStep params within stream width bounded occurrence state =
      resultSetConstant (resultWord (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target)
        ((QueryColumns.assignment occurrence).target.value
          (exceptionalStep params within (QueryColumns.assignment occurrence)
            (preparedPoint stream width bounded state))) state := by
  let enabled : Raw capacity := Enable.step capacity stream width bounded state
  let grouped := (streamPlacement capacity stream).grouping enabled
  let ports := QueryColumns.assignment occurrence
  let value := ports.target.value (exceptionalStep params within ports grouped.1)
  let setTarget : Raw capacity → Raw capacity :=
    resultSetConstant (resultWord (Nat.le_refl capacity) ports.target) value
  let toggle : Raw capacity → Raw capacity := Enable.step capacity stream width bounded
  have column := exceptional_selected_fullWord_set params within occurrence special grouped clean
    sourceCanonical targetCanonical
  have placed := placed_set_of_grouped params within stream occurrence enabled value column
  have toggled : toggle (placedStep params within stream occurrence enabled) =
      toggle (setTarget enabled) := congrArg toggle placed
  have commute : toggle (setTarget enabled) = setTarget (toggle enabled) :=
    enable_fullWord_set capacity ports.target stream width bounded value enabled
  have disabled : toggle enabled = state := Enable.step_step capacity stream width bounded state
  have originalBody : bodyStep params within stream width bounded occurrence state =
      toggle (placedStep params within stream occurrence enabled) := rfl
  exact originalBody.trans (toggled.trans (commute.trans (congrArg setTarget disabled)))

end
end Point.Window.Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
