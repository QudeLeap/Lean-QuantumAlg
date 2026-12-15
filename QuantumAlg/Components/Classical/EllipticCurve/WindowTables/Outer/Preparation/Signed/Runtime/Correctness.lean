/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Record
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Stored

/-!
# Actual signed table values from stored p and a

The runtime code has no curve or modulus specification argument. The original
point-order and input-value hypotheses interpret its real returned Store.
The initial native copies establish the constants consumed by shared-modulus
subtraction and every subsequent finite base step, with no prebuilt table or
preprocessing certificate supplied by the caller.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.Modular.NativePower

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width baseCount : Nat}

attribute [local irreducible] callbackRecord Signed.callbackRecord

/-- Runtime scratch release returns every actual finite row and preserves both original points. -/
lemma scope_actualRecord_post (frame : Frame ctx width (2 * (baseCount + 1)))
    (curve : CurveSpec width) (base target : CInputRef ctx (PointShape width))
    (environment : model.Environment)
    (first second : QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.AffinePoint curve.curve)
    (order : Nat) (prime : order.Prime) (large : 3 < order)
    (firstOrder : addOrderOf first.toMathlib = order)
    (secondOrder : addOrderOf second.toMathlib = order)
    (baseFree : InputFree frame base) (targetFree : InputFree frame target) :
    ∃ step : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (scope (model := model) frame base target).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (scope (model := model) frame base target).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := step (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before, Constants frame curve before.1 →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        Constants frame curve (step before).1.1 ∧
          pairedRows curve frame first second (step before).1.1 ∧
          (step before).1.1.read base = before.1.read base ∧
          (step before).1.1.read target = before.1.read target := by
  apply withCells_actualRecord_post environment ctx (scratchShapes width)
    (callbackBody frame base target)
    (fun source returned => Constants frame curve source →
      PointRepresents curve (source.read base) first.toMathlib →
      PointRepresents curve (source.read target) second.toMathlib →
      Constants frame curve returned ∧ pairedRows curve frame first second returned ∧
        returned.read base = source.read base ∧ returned.read target = source.read target)
  intro inner cells distinct lift separated
  refine ⟨callbackRecord frame curve.field base target cells distinct lift separated environment,
    callback_execute frame curve.field base target cells distinct lift separated environment, ?_⟩
  intro source before reads
  refine ⟨lift.restrict (callbackRecord frame curve.field base target cells distinct lift
    separated environment before).1.1, ?_, lift.workspaceTransport_restrict_readsAs _⟩
  intro constants baseRep targetRep
  have modulusValue : (before.1.read (lift.liftInput (wordRead frame.modulus))).toNat =
      curve.field.modulus := by
    rw [reads (wordRead frame.modulus), constants.modulus]
    rfl
  rw [callbackRecord_store_eq frame curve.field base target cells distinct lift separated
    environment before modulusValue]
  exact Signed.callback_restricted_post frame curve base target cells distinct lift separated
    environment source before reads first second order prime large firstOrder secondOrder
    baseRep targetRep constants (baseFree.outputs frame base) (targetFree.outputs frame target)

/-- Actual caller p/a copies feed the specification-free program and its complete table record. -/
lemma prepareFrom_actualRecord_post (frame : Frame ctx width (2 * (baseCount + 1)))
    (curve : CurveSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) (environment : model.Environment)
    (first second : QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.AffinePoint curve.curve)
    (order : Nat) (prime : order.Prime) (large : 3 < order)
    (firstOrder : addOrderOf first.toMathlib = order)
    (secondOrder : addOrderOf second.toMathlib = order)
    (widthPositive : 0 < width)
    (coefficientFree : frame.modulus.key ∉ coefficient.storageKeys)
    (baseFree : InputFree frame base) (targetFree : InputFree frame target) :
    ∃ step : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (prepareFrom (model := model) frame modulus coefficient base target).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (prepareFrom (model := model) frame modulus coefficient base target).execute
          environment Reference state = state.mapClassical (fun entry =>
            let result := step (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before, before.1.read modulus = .unsignedWord curve.field.extendedWord →
        ((before.1.read coefficient).toNat : ZMod curve.field.modulus) = curve.curve.a →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        (before.1.read (.storage frame.zero.toCStorageRef)).toNat = 0 →
        (before.1.read (.storage frame.one.toCStorageRef)).toNat = 0 →
        Constants frame curve (step before).1.1 ∧
          pairedRows curve frame first second (step before).1.1 ∧
          (step before).1.1.read base = before.1.read base ∧
          (step before).1.1.read target = before.1.read target := by
  obtain ⟨bodyRecord, bodyEquation, bodyCorrect⟩ := scope_actualRecord_post (model := model)
    frame curve base target environment first second order prime large firstOrder secondOrder
    baseFree targetFree
  let initial := Circuit.preserveHiddenRecord (model := model)
    (frame.initializationFromRecord (model := model) modulus coefficient)
  refine ⟨Circuit.sequenceRecord (frame.initializeFrom modulus coefficient)
    (scope frame base target) initial bodyRecord, ?_, ?_⟩
  · apply Circuit.execute_sequenceRecord
    · intro reference history historyFinite state
      exact (frame.initializeFrom_execute modulus coefficient environment reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
    · exact bodyEquation
  · intro before pValue aValue baseRep targetRep zeroInitial oneInitial
    rw [Circuit.sequenceRecord_store]
    have initialized := initializedFrom_post (model := model) frame curve modulus coefficient
      base target before.1 widthPositive coefficientFree baseFree targetFree pValue aValue
      zeroInitial oneInitial
    have baseKept : (initial before).1.1.read base = before.1.read base := initialized.2.1
    have targetKept : (initial before).1.1.read target = before.1.read target := initialized.2.2
    have correct := bodyCorrect (initial before).1 initialized.1
      (by rw [baseKept]; exact baseRep) (by rw [targetKept]; exact targetRep)
    exact ⟨correct.1, correct.2.1, correct.2.2.1.trans baseKept,
      correct.2.2.2.trans targetKept⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
