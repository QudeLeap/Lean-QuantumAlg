/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Resources.Hybrid
import all QuantumAlg.Core.Base.Accounting.ResourcePool.Filter
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Resources.Events
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.FiniteEnvelope
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Closed event coordinates for shared arithmetic and table layers -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open QuantumAlg.ClassicalRoutines.Modular.NativePower
open scoped BigOperators

noncomputable section

private abbrev ClosedModel := ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model .empty

private def sumDoubles {Pool : Type} [AddCommMonoid Pool]
    (add coefficient multiply sub write : Pool) : Pool :=
  add + (coefficient + (multiply + (add + (add + (add + (multiply + (add + (multiply +
    (sub + (sub + (multiply + (sub + (write + write)))))))))))))

private lemma sumDoubles_eq {Pool : Type} [AddCommMonoid Pool]
    (add coefficient multiply sub write : Pool) :
    (∑ index : Fin 15, (![add, coefficient, multiply, add, add, add, multiply, add,
      multiply, sub, sub, multiply, sub, write, write] : Fin 15 → Pool) index) =
      sumDoubles add coefficient multiply sub write := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, sumDoubles]

private def doubleNativeEnvelope (width length : Nat) : ResourcePool ClosedModel :=
  sumDoubles
    (ResourcePool.ofList (Field.Native.Shared.addTrace ClosedModel width))
    (Field.Native.Shared.finiteCoefficientEnvelope ClosedModel width)
    (multiplyEnvelope ClosedModel width)
    (ResourcePool.ofList (Field.Native.Shared.subTrace ClosedModel width))
    (WindowTables.Accounting.rowWriteEnvelope ClosedModel width length)

private lemma original_doubleEnvelope_eq {width : Nat} (length : Nat) (spec : ModulusSpec width) :
    WindowTables.CoordinateFrame.doubleEnvelope ClosedModel length spec =
      doubleNativeEnvelope width length := by
  unfold WindowTables.CoordinateFrame.doubleEnvelope
    WindowTables.CoordinateFrame.doubleSlotEnvelope doubleNativeEnvelope
  rw [Field.Native.Shared.sharedCoefficientEnvelope_eq_finite]
  exact sumDoubles_eq _ _ _ _ _

private def label (coordinate : Resource.ClassicalOpLabel) : Resource.Event ClosedModel :=
  .classicalOperation coordinate

private def rawInitializationLiteral : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [
    (label (.wordUnary .copy 257), 2), (label (.wordUnary .increment 259), 2),
    (label (.wordBinary .equal 257), 1), (label (.bit .not), 1)]

private def rawStepLiteral : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [
    (label (.divRem 257 257), 1), (label (.wordResize 257 259), 1),
    (label (.wordBinary .mulLow 259), 2), (label (.wordBinary .sub 259), 2),
    (label (.wordUnary .copy 259), 4), (label (.wordUnary .copy 257), 2),
    (label (.wordBinary .equal 257), 1), (label (.bit .not), 1)]

private def rawOutputLiteral : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [(label (.wordUnary .copy 257), 1), (label (.wordUnary .copy 259), 2)]

private def signedMagnitudeLabels : List (Resource.Event ClosedModel × Nat) :=
  [(label (.wordUnary .complement 259), 2), (label (.wordUnary .shiftRight 259), 1),
    (label (.wordUnary .increment 259), 2), (label (.wordBinary .lessThan 259), 1),
    (label (.bit .not), 1), (label (.wordUnary .copy 259), 1)]

private def signedReductionLabels : List (Resource.Event ClosedModel × Nat) :=
  [(label (.divRem 259 257), 1), (label (.wordResize 257 256), 2),
    (label (.wordResize 256 257), 1), (label (.wordBinary .sub 257), 1),
    (label (.divRem 257 257), 1), (label (.wordUnary .copy 256), 1)]

private def signedCorrectionLiteral : ResourcePool ClosedModel :=
  ResourcePool.ofCounts (signedMagnitudeLabels ++ signedReductionLabels)

private def coefficientLiteral : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.wordUnary .copy 257)) +
    ((ResourcePool.singleton (label (.wordResize 256 257)) +
      (rawInitializationLiteral + (ResourcePool.scale 515 rawStepLiteral + rawOutputLiteral))) +
      signedCorrectionLiteral)

private lemma singleton_nsmul (event : Resource.Event ClosedModel) (count : Nat) :
    ResourcePool.singleton event count = count • ResourcePool.singleton event :=
  (Multiset.nsmul_singleton event count).symm

private lemma ofCounts_cons_nsmul (event : Resource.Event ClosedModel) (count : Nat)
    (tail : List (Resource.Event ClosedModel × Nat)) :
    ResourcePool.ofCounts ((event, count) :: tail) =
      count • ResourcePool.singleton event + ResourcePool.ofCounts tail := by
  rw [ResourcePool.ofCounts_cons, singleton_nsmul]

private lemma closed_coordinate (coordinate : Resource.ClassicalOpLabel) :
    BitWord.selectedCoordinate (execution := ClosedModel) coordinate = coordinate := rfl

private lemma raw_initialization_eq_literal :
    NumberTheory.XGCD.Native.initializationLedger ClosedModel 257 259 = rawInitializationLiteral :=
  rfl

private lemma raw_active_eq_literal :
    NumberTheory.XGCD.Native.activeLedger ClosedModel 257 259 = rawStepLiteral :=
  rfl

private lemma raw_output_eq_literal :
    NumberTheory.XGCD.Native.outputLedger ClosedModel 257 259 = rawOutputLiteral :=
  rfl

private lemma correction_eq_literal :
    NumberTheory.Checked.SignedReduction.Native.signedReductionLedger ClosedModel 256 =
      signedCorrectionLiteral := by
  simp only [NumberTheory.Checked.SignedReduction.Native.signedReductionLedger,
    signedCorrectionLiteral, signedMagnitudeLabels, signedReductionLabels, List.cons_append,
    List.nil_append, NumberTheory.XGCD.Native.nativeEvent, label, closed_coordinate, Nat.reduceAdd]

private lemma coefficient_eq_literal :
    Field.Native.Shared.finiteCoefficientEnvelope ClosedModel 256 = coefficientLiteral := by
  simp only [Field.Native.Shared.finiteCoefficientEnvelope, Field.Native.Shared.coordinate,
    coefficientLiteral, Nat.reduceAdd, Nat.reduceMul, raw_initialization_eq_literal,
    raw_active_eq_literal, raw_output_eq_literal, correction_eq_literal, label, closed_coordinate,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
