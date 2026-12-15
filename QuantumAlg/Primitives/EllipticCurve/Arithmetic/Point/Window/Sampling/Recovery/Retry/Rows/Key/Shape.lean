/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all
  QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame.Retained

/-! # The original table operands have keys distinct from the sampled offset. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution ClassicalWorkspace Query.Sparse.Source
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalRoutines.Modular.NativePower

noncomputable section

/-- The paid row reads only the six stable table entries. -/
private lemma paid_row_operand_keys {ctx : RuntimeCtx .quantum} {width rows : Nat}
    (frame : Outer.Frame ctx width rows) (row : Fin rows) :
    (divisionOperands frame row).storageKeys =
      [frame.modulus.key, frame.zero.key, frame.one.key, frame.curveA.key,
        frame.x.key, frame.y.key] := by
  simp only [divisionOperands, wordRead, rowRead, CInputRef.storageKeys,
    List.cons_append, List.nil_append]

private lemma frame_key_partition {ctx : RuntimeCtx .quantum} {width rows : Nat}
    (frame : Outer.Frame ctx width rows) :
    List.ofFn frame.keyAt =
      [frame.product.key, frame.inverse.key, frame.temporary.key, frame.slope.key] ++
        [frame.modulus.key, frame.zero.key, frame.one.key, frame.curveA.key, frame.x.key,
          frame.y.key] := by
  simp only [Outer.Frame.keyAt, List.ofFn_succ, List.ofFn_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, List.cons_append, List.nil_append]

private lemma paid_row_avoids_of_frame_avoids {ctx : RuntimeCtx .quantum} {width rows : Nat}
    (frame : Outer.Frame ctx width rows) (row : Fin rows)
    (offset : CInputRef ctx (PointEquality.RawPointShape width))
    (separate : List.Disjoint (List.ofFn frame.keyAt) offset.storageKeys)
    (key : StorageKey) (read : key ∈ (divisionOperands frame row).storageKeys) :
    key ∉ offset.storageKeys := by
  rw [paid_row_operand_keys] at read
  rw [frame_key_partition] at separate
  exact List.disjoint_left.mp separate (List.mem_append_right _ read)

private lemma transported_table_frame_keys
    {ctx inner : RuntimeCtx .quantum} {width rows : Nat}
    (frame : Outer.Frame ctx width rows) (lift : Transport ctx inner) :
    List.ofFn (frame.transport lift).keyAt = List.ofFn frame.keyAt := by
  simp only [Outer.Frame.keyAt, Outer.Frame.transport, List.ofFn_succ, List.ofFn_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Transport.liftWrite_key]

private lemma lifted_paid_keys_disjoint {ctx inner : RuntimeCtx .quantum}
    {width rows : Nat} {shape : CShape} (lift : Transport ctx inner)
    (frame : Outer.Frame ctx width rows) (input : CInputRef ctx shape)
    (avoids : List.Disjoint (List.ofFn frame.keyAt) input.storageKeys) :
    List.Disjoint (List.ofFn (frame.transport lift).keyAt) (lift.liftInput input).storageKeys := by
  simpa only [transported_table_frame_keys frame lift, lift.liftInput_storageKeys input]
    using avoids

private lemma retained_table_keys_avoid_old_read {ctx : RuntimeCtx .quantum}
    {width count : Nat} {shape : CShape} (input : CInputRef ctx shape) :
    List.Disjoint (List.ofFn (Outer.Preparation.Signed.retainedFrame ctx width count).keyAt)
      ((RetainedCells.transport ctx (Outer.sharedShapes width (2 * (count + 1)))).liftInput
        input).storageKeys := by
  let shapes := Outer.sharedShapes width (2 * (count + 1))
  let lift := RetainedCells.transport ctx shapes
  have keys : List.ofFn (Outer.Preparation.Signed.retainedFrame ctx width count).keyAt =
      (RetainedCells.references ctx shapes).keys :=
    Outer.Frame.ofRetainedCells_keys (RetainedCells.references ctx shapes)
      (RetainedCells.references_keys_nodup ctx shapes)
  change List.Disjoint (List.ofFn (Outer.Preparation.Signed.retainedFrame ctx width count).keyAt)
    (lift.liftInput input).storageKeys
  rw [keys, lift.liftInput_storageKeys input]
  apply List.disjoint_left.mpr
  intro key copied retained
  exact List.disjoint_left.mp (RetainedCells.references_keys_disjoint_base ctx shapes)
    copied (CInputRef.storageKeys_subset_context input retained)

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
