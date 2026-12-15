/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Literal
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Model
import Mathlib.Tactic.Abel

/-! # Shared affine arithmetic in the offset and verification passes -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open Add.Native
open scoped BigOperators

noncomputable section

private def literalPointPack : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.nominalEncoding (.packEllipticCurvePoint 256))]

private def literalInfinity : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.bit .not), label (.nominalEncoding (.packEllipticCurvePoint 256))]

private def literalClassifier : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.nominalEncoding (.unpackEllipticCurvePoint 256)),
    label (.nominalEncoding (.unpackEllipticCurvePoint 256)), label (.wordBinary .equal 256),
    label (.wordBinary .equal 256), label (.wordBinary .equal 256)]

private def literalAffine : ResourcePool ClosedModel :=
  coefficientLiteral + (ResourcePool.scale 3 literalMul +
    (ResourcePool.scale 4 literalSub + literalPointPack))

private lemma affine_eq_literal : Runtime.affineEnvelope ClosedModel 256 = literalAffine := by
  simp only [Runtime.affineEnvelope, Runtime.affineStageEnvelope, literalAffine, literalPointPack,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Field.Native.Shared.sharedCoefficientEnvelope_eq_finite,
    coefficient_eq_literal, sharedMul_eq_literal,
    sharedSub_eq_literal, label, closed_coordinate, ResourcePool.scale,
    add_zero]
  abel

private def literalDoubling : ResourcePool ClosedModel :=
  literalMul + (ResourcePool.scale 4 literalAdd +
    (ResourcePool.ofList [label (.wordUnary .copy 256)] + literalAffine))

private lemma doubling_eq_literal : Runtime.doublingEnvelope ClosedModel 256 = literalDoubling := by
  simp only [Runtime.doublingEnvelope, Runtime.doublingStageEnvelope, literalDoubling,
    Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    sharedMul_eq_literal, sharedAdd_eq_literal,
    Runtime.doublingCopyTrace, label, closed_coordinate, affine_eq_literal,
    ResourcePool.scale, add_zero]
  abel

private def literalGeneric : ResourcePool ClosedModel :=
  literalSub + (literalSub + literalAffine)

private def literalAddition : ResourcePool ClosedModel :=
  literalClassifier + ResourcePool.max literalPointPack (ResourcePool.max literalPointPack
    (ResourcePool.max
      (ResourcePool.max (ResourcePool.max literalInfinity literalDoubling) literalInfinity)
      literalGeneric))

private lemma addition_eq_literal : Runtime.additionEnvelope ClosedModel 256 = literalAddition := by
  simp only [Runtime.additionEnvelope, literalAddition, Runtime.additionBranchEnvelope,
    Runtime.caseMaximum, Runtime.additionArmEnvelope, Runtime.genericEnvelope,
    literalClassifier, classifierTrace, literalPointPack, literalInfinity, infinityTrace,
    doubling_eq_literal, literalGeneric, affine_eq_literal, sharedSub_eq_literal,
    label, closed_coordinate]

private def literalEquality : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.nominalEncoding (.unpackEllipticCurvePoint 256)),
    label (.nominalEncoding (.unpackEllipticCurvePoint 256)), label (.bit .xor), label (.bit .not),
    label (.wordBinary .equal 256), label (.wordBinary .equal 256), label (.bit .and),
    label (.bit .and)]

private lemma point_comparison_eq_literal :
    PointEquality.coreEnvelope ClosedModel 256 = literalEquality := rfl

private def literalScalar (width : Nat) : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.wordUnary .copy 257)) +
    (literalInfinity + ResourcePool.scale width (literalAddition + literalAddition))

private lemma scalar_eq_literal (width : Nat) :
    ScalarMul.Native.Runtime.Input.envelope ClosedModel 256 width = literalScalar width := by
  unfold ScalarMul.Native.Runtime.Input.envelope ScalarMul.Native.Runtime.scalarEnvelope
  rw [addition_eq_literal]
  rfl

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
