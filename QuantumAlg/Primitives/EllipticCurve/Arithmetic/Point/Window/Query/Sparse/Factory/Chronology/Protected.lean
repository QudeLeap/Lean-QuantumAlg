/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Protection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads

/-! # The persistent builder work is disjoint from every original signed-row operand -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalRoutines.Modular.NativePower

private lemma division_operands_work_free {ctx : RuntimeCtx .quantum} {width rowCount : Nat}
    (frame : Outer.Frame ctx width rowCount) (row : Fin rowCount) :
    ∀ key ∈ frame.workKeys, key ∉ (divisionOperands frame row).storageKeys := by
  let stable := [frame.modulus.key, frame.zero.key, frame.one.key, frame.curveA.key,
    frame.x.key, frame.y.key]
  have distinct : (frame.workKeys ++ stable).Nodup := frame.distinct
  have separate := List.disjoint_of_nodup_append distinct
  intro key work input
  have belongs : key ∈ stable := by
    simpa only [divisionOperands, wordRead, rowRead, CInputRef.storageKeys,
      List.cons_append, List.nil_append] using input
  exact List.disjoint_left.mp separate work belongs

private lemma division_inputs_work_free {ctx : RuntimeCtx .quantum} {width rowCount : Nat}
    (frame : Outer.Frame ctx width rowCount) (row : Fin rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape width))
    (offsetFree : ∀ key ∈ frame.workKeys, key ∉ offset.storageKeys) :
    ∀ key ∈ frame.workKeys, key ∉ (divisionInputs frame offset row).storageKeys := by
  intro key work found
  rcases List.mem_append.mp found with throughOffset | operand
  · exact offsetFree key work throughOffset
  · exact division_operands_work_free frame row key work operand

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
