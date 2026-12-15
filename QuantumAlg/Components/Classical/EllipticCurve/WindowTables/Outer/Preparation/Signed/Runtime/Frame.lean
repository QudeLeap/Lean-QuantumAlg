/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Record
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Retained

/-!
# Complete caller frame of the same runtime table record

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

/-- The actual shared-modulus callback preserves every untouched structural caller read. -/
lemma callbackRecord_read_other {outer inner : RuntimeCtx model.kind}
    (frame : Frame outer width (2 * (baseCount + 1)))
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (base target : CInputRef outer (PointShape width))
    (cells : Cells inner (scratchShapes width)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separated : cells.TransportSeparated lift)
    (environment : model.Environment) (before : Store inner × model.HiddenState)
    {shape : CShape} (observed : CInputRef outer shape)
    (free : OutputFree frame.coordinates observed) :
    (callbackRecord frame spec base target cells distinct lift separated
      environment before).1.1.read (lift.liftInput observed) =
        before.1.read (lift.liftInput observed) := by
  let scratch := scratchOfCells cells
  let localFrame := frame.transport lift
  let unpacked := twoUnpackStore (lift.liftInput base) (lift.liftInput target)
    scratch.rawBase scratch.rawTarget before.1
  have avoids := scratch_avoids_original lift cells separated observed
  unfold callbackRecord
  rw [twoUnpackThenRecord_state]
  change (localFrame.pairedFamiliesRecord spec (rawX scratch.rawBase) (rawY scratch.rawBase)
    (rawX scratch.rawTarget) (.storage scratch.signedY.toCStorageRef) environment
      ((Field.Native.Shared.subIntoWordStep (environment := environment)
        (.storage localFrame.zero.toCStorageRef) (rawY scratch.rawTarget) localFrame.modulus
          scratch.signedY unpacked).1, before.2)).1.1.read (lift.liftInput observed) = _
  rw [Signed.pairedFamiliesRecord_read_other _ _ _ _ _ _ _ _ _
    (outputFree_transport frame lift observed free)]
  rw [Field.Native.Shared.sharedSubIntoWordStep_store]
  rw [Store.read_write_of_not_mem_storageKeys _ _ _ _ avoids.2.2]
  exact twoUnpackStore_read_other (lift.liftInput base) (lift.liftInput target)
    scratch.rawBase scratch.rawTarget before.1 (lift.liftInput observed)
    avoids.1 avoids.2.1

attribute [local irreducible] callbackRecord Signed.callbackRecord

/-- Runtime scratch release returns every actual finite row and preserves both original points. -/
lemma scope_actualRecord_frame (frame : Frame ctx width (2 * (baseCount + 1)))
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
      ∀ before,
        (∀ {shape : CShape} (observed : CInputRef ctx shape), InputFree frame observed →
          (step before).1.1.read observed = before.1.read observed) ∧
        (Constants frame curve before.1 →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        Constants frame curve (step before).1.1 ∧
          pairedRows curve frame first second (step before).1.1 ∧
          (step before).1.1.read base = before.1.read base ∧
          (step before).1.1.read target = before.1.read target) := by
  apply withCells_actualRecord_post environment ctx (scratchShapes width)
    (callbackBody frame base target)
    (fun source returned =>
      (∀ {shape : CShape} (observed : CInputRef ctx shape), InputFree frame observed →
        returned.read observed = source.read observed) ∧
      (Constants frame curve source →
      PointRepresents curve (source.read base) first.toMathlib →
      PointRepresents curve (source.read target) second.toMathlib →
      Constants frame curve returned ∧ pairedRows curve frame first second returned ∧
        returned.read base = source.read base ∧ returned.read target = source.read target))
  intro inner cells distinct lift separated
  refine ⟨callbackRecord frame curve.field base target cells distinct lift separated environment,
    callback_execute frame curve.field base target cells distinct lift separated environment, ?_⟩
  intro source before reads
  refine ⟨lift.restrict (callbackRecord frame curve.field base target cells distinct lift
    separated environment before).1.1, ⟨?_, ?_⟩,
      lift.workspaceTransport_restrict_readsAs _⟩
  · intro shape observed free
    exact (lift.workspaceTransport_restrict_readsAs _ observed).symm.trans
      ((callbackRecord_read_other frame curve.field base target cells distinct lift separated
        environment before observed (free.outputs frame observed)).trans (reads observed))
  · intro constants baseRep targetRep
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
lemma prepareFrom_actualRecord_frame (frame : Frame ctx width (2 * (baseCount + 1)))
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
      ∀ before,
        (∀ {shape : CShape} (observed : CInputRef ctx shape), InputFree frame observed →
          (step before).1.1.read observed = before.1.read observed) ∧
        (before.1.read modulus = .unsignedWord curve.field.extendedWord →
        ((before.1.read coefficient).toNat : ZMod curve.field.modulus) = curve.curve.a →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        (before.1.read (.storage frame.zero.toCStorageRef)).toNat = 0 →
        (before.1.read (.storage frame.one.toCStorageRef)).toNat = 0 →
        Constants frame curve (step before).1.1 ∧
          pairedRows curve frame first second (step before).1.1 ∧
          (step before).1.1.read base = before.1.read base ∧
          (step before).1.1.read target = before.1.read target) := by
  obtain ⟨bodyRecord, bodyEquation, bodyCorrect⟩ := scope_actualRecord_frame (model := model)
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
  · intro before
    rw [Circuit.sequenceRecord_store]
    refine ⟨?_, ?_⟩
    · intro shape observed free
      exact ((bodyCorrect (initial before).1).1 observed free).trans
        (frame.initializationFromRecord_read_other (model := model) modulus coefficient
          before.1 observed (free 4) (free 7) (free 6))
    · intro pValue aValue baseRep targetRep zeroInitial oneInitial
      have initialized := initializedFrom_post (model := model) frame curve modulus coefficient
        base target before.1 widthPositive coefficientFree baseFree targetFree pValue aValue
        zeroInitial oneInitial
      have baseKept : (initial before).1.1.read base = before.1.read base := initialized.2.1
      have targetKept : (initial before).1.1.read target = before.1.read target := initialized.2.2
      have correct := (bodyCorrect (initial before).1).2 initialized.1
        (by rw [baseKept]; exact baseRep) (by rw [targetKept]; exact targetRep)
      exact ⟨correct.1, correct.2.1, correct.2.2.1.trans baseKept,
        correct.2.2.2.trans targetKept⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
