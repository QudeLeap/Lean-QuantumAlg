/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Source.Word

/-!
# Actual original-frame negative square as a target-only physical update

The incoming point label is arbitrary except for its actual clean copy word
and arithmetic flags. Its complete grouping is derived from that label.
The native equation therefore consumes the real label rather than a caller
execution certificate, and all unselected capacity systems remain intact.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseAccumulate.Square

noncomputable section

open QuantumAlg.EncodedBit
open Window.Query.Sparse.Source.Word

variable (params : Sparse.Parameters) {capacity : Nat}
  (within : Sparse.width params ≤ capacity) (ports : PortAssignment)

/-- Clean flags and the actual zero copy read reconstruct the same original whole point label. -/
lemma point_sparse_square_reconstruct (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (copyZero : ports.multiplier.fieldValue (Sparse.width params) state =
      Sparse.Horner.zeroWord params) :
    let grouped := (Placement.layout within ports).grouping state
    frame params within ports grouped.1.1.1.1 grouped.1.1.1.2 grouped.2.2 = state := by
  intro grouped
  have zero : grouped.2.1 = Sparse.Horner.zeroWord params :=
    (Placement.grouping_multiplier within ports state).trans copyZero
  have rebuilt := arithmeticState_reconstruct params within ports state clean
  change (Placement.layout within ports).grouping.symm
    (((((grouped.1.1.1.1, grouped.1.1.1.2), false), (false, false)),
      (grouped.2.1, grouped.2.2))) = state at rebuilt
  rw [zero] at rebuilt
  exact rebuilt

/-- Writing the original physical target changes no source, copy, flag or retained coordinate. -/
lemma point_sparse_square_target_set (source target value : Sparse.Word params)
    (retained : Placement.Rest within ports) :
    WindowLookup.resultSetConstant (fieldTarget within ports) value
      (frame params within ports source target retained) =
        frame params within ports source value retained := by
  apply (Placement.layout within ports).grouping.injective
  have located := (Placement.layout within ports).grouping_resultSetConstant
    (groupedTarget within ports) value (frame params within ports source target retained)
  rw [placed_groupedTarget] at located
  have before : (Placement.layout within ports).grouping
      (frame params within ports source target retained) =
      (((((source, target), false), (false, false)),
        (Sparse.Horner.zeroWord params, retained))) := Equiv.apply_symm_apply _ _
  have after : (Placement.layout within ports).grouping
      (frame params within ports source value retained) =
      (((((source, value), false), (false, false)),
        (Sparse.Horner.zeroWord params, retained))) := Equiv.apply_symm_apply _ _
  exact located.trans ((congrArg
    (WindowLookup.resultSetConstant (groupedTarget within ports) value) before).trans
      ((groupedTarget_set within ports source target value (Sparse.Horner.zeroWord params)
        false false false retained).trans after.symm))

variable (odd : Sparse.modulus params % 2 = 1)
  (outer : EncodedBit (Placement.restEncoding within ports))

/-- The native program consumes the actual original label and changes its actual target only. -/
lemma point_sparse_square_state_ket (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (copyZero : ports.multiplier.fieldValue (Sparse.width params) state =
      Sparse.Horner.zeroWord params)
    (sourceCanonical : Sparse.Canonical params
      ((Placement.layout within ports).grouping state).1.1.1.1)
    (targetCanonical : Sparse.Canonical params
      ((Placement.layout within ports).grouping state).1.1.1.2) :
    let grouped := (Placement.layout within ports).grouping state
    let value := Sparse.Accumulate.Inverse.differenceWord params grouped.1.1.1.1
      grouped.1.1.1.1 grouped.1.1.1.2 (outer.get grouped.2.2)
    (program params within ports odd outer).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Frame.encoding capacity).encode state))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Frame.encoding capacity).encode
          (WindowLookup.resultSetConstant (fieldTarget within ports) value state))) := by
  intro grouped value
  let ket := fun original : Frame.Raw capacity =>
    NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
      ((Frame.encoding capacity).encode original))
  have input := point_sparse_square_reconstruct params within ports state clean copyZero
  have actual : (program params within ports odd outer).applyNormalized environment
      (ket (frame params within ports grouped.1.1.1.1 grouped.1.1.1.2 grouped.2.2)) =
      ket (frame params within ports grouped.1.1.1.1 value grouped.2.2) :=
    point_sparse_square_grouped_ket params within ports odd outer environment
      grouped.1.1.1.1 grouped.1.1.1.2 sourceCanonical targetCanonical grouped.2.2
  have target := (point_sparse_square_target_set params within ports grouped.1.1.1.1
    grouped.1.1.1.2 value grouped.2.2).symm.trans
      (congrArg (WindowLookup.resultSetConstant (fieldTarget within ports) value) input)
  exact (congrArg (fun original : Frame.Raw capacity =>
    (program params within ports odd outer).applyNormalized environment (ket original))
      input.symm).trans (actual.trans (congrArg ket target))

end
end SparseAccumulate.Square
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
