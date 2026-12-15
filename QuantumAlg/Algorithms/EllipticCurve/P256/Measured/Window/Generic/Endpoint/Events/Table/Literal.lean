/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Profile

/-! # Literal native coordinates for the retained-table build inside each paid window -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open scoped BigOperators

noncomputable section

private def literalAdd : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [
    (label (.wordResize 256 257), 2), (label (.addCarry 257), 1),
    (label (.divRem 257 257), 1), (label (.wordResize 257 256), 1)]

private def literalSub : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [
    (label (.wordResize 256 257), 2), (label (.addCarry 257), 1), (label (.subBorrow 257), 1),
    (label (.divRem 257 257), 1), (label (.wordResize 257 256), 1)]

private def literalMul : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [
    (label (.mulFull 256 256), 1), (label (.divRem 512 257), 1), (label (.wordResize 257 256), 1)]

private lemma sharedAdd_eq_literal :
    ResourcePool.ofList (Field.Native.Shared.addTrace ClosedModel 256) = literalAdd := by
  simp only [literalAdd, Field.Native.Shared.addTrace, Field.Native.additionPrefixTrace,
    Modular.Reduce.Native.reductionEvents, ResourcePool.ofList_append, ResourcePool.ofList_cons,
    ResourcePool.ofList_nil, ofCounts_cons_nsmul, ResourcePool.ofCounts_nil,
    label, closed_coordinate, add_zero, one_nsmul, two_nsmul, add_assoc]

private lemma sharedSub_eq_literal :
    ResourcePool.ofList (Field.Native.Shared.subTrace ClosedModel 256) = literalSub := by
  simp only [literalSub, Field.Native.Shared.subTrace, Modular.Reduce.Native.reductionEvents,
    ResourcePool.ofList_append, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    ofCounts_cons_nsmul, ResourcePool.ofCounts_nil, label, closed_coordinate, add_zero,
    one_nsmul, two_nsmul, add_assoc]

private lemma sharedMul_eq_literal :
    Modular.NativePower.multiplyEnvelope ClosedModel 256 = literalMul := by
  simp only [literalMul, Modular.NativePower.multiplyEnvelope, ofCounts_cons_nsmul,
    ResourcePool.ofCounts_nil, label, closed_coordinate, add_zero, one_nsmul, add_assoc]

private def literalComponent (length : Nat) : Fin 6 → ResourcePool ClosedModel :=
  ![literalAdd, literalSub, literalMul, ResourcePool.singleton (label (.vector .write length 256)),
    coefficientLiteral, ResourcePool.singleton (label (.wordResize 256 256))]

private lemma component_eq_literal (length : Nat) :
    componentPool 256 length = literalComponent length := by
  simp only [componentPool, literalComponent, sharedAdd_eq_literal, sharedSub_eq_literal,
    sharedMul_eq_literal, WindowTables.Accounting.rowWriteEnvelope, coefficient_eq_literal,
    label, closed_coordinate]

/-- Original full-table preparation with independently written native coordinates and counts. -/
def fullTableNativeLiteral : ResourcePool ClosedModel :=
  ResourcePool.scale 458820 literalAdd + (ResourcePool.scale 589764 literalSub +
    (ResourcePool.scale 720849 literalMul +
      (ResourcePool.singleton (label (.vector .write 65536 256)) 851912 +
        (ResourcePool.scale 31 coefficientLiteral +
          ResourcePool.singleton (label (.wordResize 256 256)) 16))))

/-- Original tail-table preparation with independently written native coordinates and counts. -/
def tailTableNativeLiteral : ResourcePool ClosedModel :=
  ResourcePool.scale 120 literalAdd + (ResourcePool.scale 120 literalSub +
    (ResourcePool.scale 153 literalMul +
      (ResourcePool.singleton (label (.vector .write 16 256)) 188 +
        (ResourcePool.scale 7 coefficientLiteral +
          ResourcePool.singleton (label (.wordResize 256 256)) 4))))

/-- Native normalization of the original 65,536-row table allowance. -/
lemma fullTableAllowance_eq_literal : fullTableAllowance = fullTableNativeLiteral := by
  simp only [fullTableAllowance, fullTableNativeLiteral, interpretCounts_apply,
    component_eq_literal,
    literalComponent, fullTableProfile, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ResourcePool.scale, add_zero,
    singleton_nsmul (label (.vector .write 65536 256)) 851912,
    singleton_nsmul (label (.wordResize 256 256)) 16]

/-- Native normalization of the original 16-row tail table allowance. -/
lemma tailTableAllowance_eq_literal : tailTableAllowance = tailTableNativeLiteral := by
  simp only [tailTableAllowance, tailTableNativeLiteral, interpretCounts_apply,
    component_eq_literal,
    literalComponent, tailTableProfile, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ResourcePool.scale, add_zero,
    singleton_nsmul (label (.vector .write 16 256)) 188,
    singleton_nsmul (label (.wordResize 256 256)) 4]

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
