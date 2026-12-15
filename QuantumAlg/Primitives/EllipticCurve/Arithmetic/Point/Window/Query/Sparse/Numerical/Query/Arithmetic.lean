/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Canonical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Columns

/-! # Actual sparse numerical query arithmetic -/

/-! # Actual active seeded source queries derive their complete numerical payload internally. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

private lemma prepared_enable_get (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (ports : PortAssignment)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
    (Query.Sparse.enable params within ports).get
      ((Placement.layout within ports).grouping prepared).2 =
      (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
        (Enable.step capacity stream width bounded state).1 := by
  have retained := Placement.retainedPort_get within ports
    (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within))
    (Call.Phase.Enable.outside within ports (Call.Phase.Enable.capacity_pos params within))
    (Query.Sparse.Sequence.preparedPoint stream width bounded state)
  change (Placement.retainedPort within ports _ _).get
    ((Placement.layout within ports).grouping _).2.2 = _
  refine retained.trans ?_
  unfold Query.Sparse.Sequence.preparedPoint
  rw [streamPlacement_grouping]
  split_ifs <;> rfl

lemma actual_active_raw_sum (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (ordinary : occurrence.val ≠ 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (active : (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
      (Enable.step capacity stream width bounded state).1 = true)
    (sourceBound : (WordPort.work1.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params)
    (targetBound : ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params) :
    ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.bodyStep params within stream width bounded occurrence state).1).val =
      ((WordPort.work1.value (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val +
        ((QueryColumns.assignment occurrence).target.value
          (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val) %
            Arithmetic.Sparse.modulus params := by
  let ports := QueryColumns.assignment occurrence
  let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
  have portsSource : ports.source = .work1 := QueryColumns.assignment_source occurrence
  have sourceField := Query.Sparse.Source.Word.fieldValue_eq_full (Arithmetic.Sparse.width params)
    .work1 prepared (sourceBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
  have targetField := Query.Sparse.Source.Word.fieldValue_eq_full (Arithmetic.Sparse.width params)
    ports.target prepared (targetBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
  have sourceLow : let grouped := (Placement.layout within ports).grouping prepared
      Arithmetic.Sparse.Canonical params grouped.1.1.1.1 := by
    change (((Placement.layout within ports).grouping prepared).1.1.1.1).val < _
    rw [Placement.grouping_source, portsSource]
    exact sourceField.trans_lt sourceBound
  have selected : (Query.Sparse.enable params within ports).get
      ((Placement.layout within ports).grouping prepared).2 = true :=
    (prepared_enable_get params within ports stream width bounded state).trans active
  have actual := body_active_full_numeric params within stream width bounded occurrence ordinary
    state clean selected sourceLow targetBound
  refine actual.trans ?_
  change (_ + _) % Arithmetic.Sparse.modulus params = _
  rw [Placement.grouping_source, Placement.grouping_target, portsSource, sourceField, targetField]

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The same actual stored negative columns produce the original affine coordinate differences. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_stored_horizontal_difference {capacity addressWidth : Nat}
    {ctx : RuntimeCtx .quantum} (curve : CurveSpec capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (addressWidth + 1)))
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store)
    (top : Bool) (address : Fin (2 ^ addressWidth))
    (first selectedPoint : AffinePoint curve.curve)
    (rowValue : selectedPoint.toMathlib = (RuntimeTable.index top address).val • point) :
    ((RuntimeTable.tableValue (store.read (table.runtimeSource 0)) top address).val +
      (coordinateWord curve first.x).val) % curve.field.modulus =
        (coordinateWord curve (first.x - selectedPoint.x)).val := by
  let _ : NeZero curve.field.modulus :=
    ⟨Nat.ne_of_gt (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos curve.field)⟩
  rw [table.runtimeTableValue_val curve point store values 0 top address, ← rowValue]
  change ((-selectedPoint.x).val + first.x.val) % curve.field.modulus =
    (first.x - selectedPoint.x).val
  rw [← ZMod.val_add, neg_add_eq_sub]

lemma original_stored_vertical_difference {capacity addressWidth : Nat}
    {ctx : RuntimeCtx .quantum} (curve : CurveSpec capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (addressWidth + 1)))
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store)
    (top : Bool) (address : Fin (2 ^ addressWidth))
    (first selectedPoint : AffinePoint curve.curve)
    (rowValue : selectedPoint.toMathlib = (RuntimeTable.index top address).val • point) :
    ((RuntimeTable.tableValue (store.read (table.runtimeSource 1)) top address).val +
      (coordinateWord curve first.y).val) % curve.field.modulus =
        (coordinateWord curve (first.y - selectedPoint.y)).val := by
  let _ : NeZero curve.field.modulus :=
    ⟨Nat.ne_of_gt (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos curve.field)⟩
  rw [table.runtimeTableValue_val curve point store values 1 top address, ← rowValue]
  change ((-selectedPoint.y).val + first.y.val) % curve.field.modulus =
    (first.y - selectedPoint.y).val
  rw [← ZMod.val_add, neg_add_eq_sub]

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
