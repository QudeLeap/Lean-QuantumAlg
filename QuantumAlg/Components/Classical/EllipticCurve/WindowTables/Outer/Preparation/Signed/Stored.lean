/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Stored.Values

/-!
# Stored parameter copies followed by the actual signed-row scope

The copied input words establish the retained constants consumed by the
fixed signed callback. The complete execution equality remains valid for
arbitrary input blocks; only the field interpretation uses the original
input values and point-domain hypotheses.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.Modular.NativePower

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width baseCount rowCount : Nat}

private lemma copied_one (frame : Frame ctx width rowCount)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width)) (store : Store ctx)
    (widthPositive : 0 < width)
    (oneInitial : (store.read (ConstantWord.targetRead frame.one)).toNat = 0) :
    ((frame.initializationFromRecord (model := model) modulus coefficient store).1.read
      (ConstantWord.targetRead frame.one)).toNat = 1 := by
  let copied := (store.applyOp (frame.modulusCopy modulus)).applyOp
    (frame.coefficientCopy coefficient)
  have pFree : frame.modulus.key ∉ (ConstantWord.targetRead frame.one).storageKeys :=
    Frame.stored_key_free _ _ (by
      have separated := frame.keyAt_ne 4 6 (by decide)
      change frame.modulus.key ≠ frame.one.key at separated
      exact separated)
  have aFree : frame.curveA.key ∉ (ConstantWord.targetRead frame.one).storageKeys :=
    Frame.stored_key_free _ _ (by
      have separated := frame.keyAt_ne 7 6 (by decide)
      change frame.curveA.key ≠ frame.one.key at separated
      exact separated)
  have kept : copied.read (ConstantWord.targetRead frame.one) =
      store.read (ConstantWord.targetRead frame.one) :=
    (Store.read_applyOp_of_not_mem_storageKeys _ (frame.coefficientCopy coefficient)
      _ aFree).trans
      (Store.read_applyOp_of_not_mem_storageKeys store (frame.modulusCopy modulus) _ pFree)
  have incremented := congrArg CShape.Value.toNat
    (Store.read_applyOp_output copied (ConstantWord.incrementOp frame.one))
  change ((copied.applyOp (ConstantWord.incrementOp frame.one)).read
    (ConstantWord.targetRead frame.one)).toNat =
      ((copied.read (ConstantWord.targetRead frame.one)).toNat + 1) %
        CShape.wordModulus width at incremented
  have fits : 1 < CShape.wordModulus width := by
    change 1 < 2 ^ width
    have lower : 2 ^ 1 ≤ 2 ^ width :=
      Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) widthPositive
    norm_num at lower
    omega
  change ((copied.applyOp (ConstantWord.incrementOp frame.one)).read
    (ConstantWord.targetRead frame.one)).toNat = 1
  rw [incremented, kept, oneInitial, Nat.zero_add, Nat.mod_eq_of_lt fits]

/-- Actual copies establish the field constants and retain both borrowed point values. -/
lemma initializedFrom_post (frame : Frame ctx width rowCount) (curve : CurveSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) (store : Store ctx)
    (widthPositive : 0 < width)
    (coefficientFree : frame.modulus.key ∉ coefficient.storageKeys)
    (baseFree : InputFree frame base) (targetFree : InputFree frame target)
    (modulusValue : store.read modulus = .unsignedWord curve.field.extendedWord)
    (coefficientValue : ((store.read coefficient).toNat : ZMod curve.field.modulus) =
      curve.curve.a)
    (zeroInitial : (store.read (.storage frame.zero.toCStorageRef)).toNat = 0)
    (oneInitial : (store.read (.storage frame.one.toCStorageRef)).toNat = 0) :
    let after := (frame.initializationFromRecord (model := model) modulus coefficient store).1
    Constants frame curve after ∧ after.read base = store.read base ∧
      after.read target = store.read target := by
  have zeroKept := frame.initializationFromRecord_read_other (model := model)
    modulus coefficient store
    (ConstantWord.targetRead frame.zero)
    (Frame.stored_key_free _ _ (by
      have separated := frame.keyAt_ne 4 5 (by decide)
      change frame.modulus.key ≠ frame.zero.key at separated
      exact separated))
    (Frame.stored_key_free _ _ (by
      have separated := frame.keyAt_ne 7 5 (by decide)
      change frame.curveA.key ≠ frame.zero.key at separated
      exact separated))
    (Frame.stored_key_free _ _ (by
      have separated := frame.keyAt_ne 6 5 (by decide)
      change frame.one.key ≠ frame.zero.key at separated
      exact separated))
  refine ⟨⟨(frame.initializationFromRecord_modulus (model := model)
    modulus coefficient store).trans modulusValue,
    (congrArg CShape.Value.toNat zeroKept).trans zeroInitial,
    copied_one frame modulus coefficient store widthPositive oneInitial, ?_⟩, ?_, ?_⟩
  · have copied := frame.initializationFromRecord_coefficient (model := model)
      modulus coefficient store coefficientFree
    exact (congrArg (fun value : CShape.Value (.unsignedWord width) =>
      (value.toNat : ZMod curve.field.modulus)) copied).trans coefficientValue
  · exact frame.initializationFromRecord_read_other (model := model) modulus coefficient store base
      (baseFree 4) (baseFree 7) (baseFree 6)
  · exact frame.initializationFromRecord_read_other (model := model)
      modulus coefficient store target
      (targetFree 4) (targetFree 7) (targetFree 6)

/-- Paid input copies feed the same actual signed scope, with its complete new prefix path. -/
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
        (prepareFrom (model := model) frame curve.field modulus coefficient base target).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (prepareFrom (model := model) frame curve.field modulus coefficient base target).execute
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
  obtain ⟨tail, tailEquation, tailCorrect⟩ := scope_actualRecord_post (model := model)
    frame curve base target
    environment first second order prime large firstOrder secondOrder baseFree targetFree
  change Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
    (scope (model := model) frame curve.field base target).Path at tail
  let initial := Circuit.preserveHiddenRecord (model := model)
    (frame.initializationFromRecord (model := model) modulus coefficient)
  refine ⟨Circuit.sequenceRecord (frame.initializeFrom modulus coefficient)
    (scope frame curve.field base target) initial tail, ?_, ?_⟩
  · apply Circuit.execute_sequenceRecord
    · intro reference history _ state
      exact (frame.initializeFrom_execute modulus coefficient environment reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
    · exact tailEquation
  · intro before pValue aValue baseRep targetRep zeroInitial oneInitial
    rw [Circuit.sequenceRecord_store]
    have initialized := initializedFrom_post (model := model) frame curve modulus coefficient
      base target before.1 widthPositive coefficientFree baseFree targetFree pValue aValue
      zeroInitial oneInitial
    have baseKept : (initial before).1.1.read base = before.1.read base := initialized.2.1
    have targetKept : (initial before).1.1.read target = before.1.read target := initialized.2.2
    have correct := tailCorrect (initial before).1 initialized.1
      (by rw [baseKept]; exact baseRep)
      (by rw [targetKept]; exact targetRep)
    exact ⟨correct.1, correct.2.1, correct.2.2.1.trans baseKept,
      correct.2.2.2.trans targetKept⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed
