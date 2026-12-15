/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.FirstMatch
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write

/-!
# Complete scan records and the actual optional scalar output

The finite subgroup promise supplies coverage of the public scan bound. The
actual final instruction packs the retained match latch and scalar cursor.
Every initialization, iteration, and output path remains in the full record;
all caller data except the supplied output retains its original value.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx outer : RuntimeCtx model.kind}
  {width capacity outputWidth : Nat}

omit [BitWord.Selected model] in
/-- Finite subgroup coverage yields a first matching index below the scan bound. -/
lemma exists_firstMatch (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (generator target : ClassicalAlgorithms.EllipticCurve.Point curve) (order : Nat)
    (small : order ≤ scanBound capacity)
    (covered : ∃ index < order, index • generator = target) :
    ∃ first < order, first < scanBound capacity ∧ first • generator = target ∧
      ∀ index < first, index • generator ≠ target := by
  refine ⟨Nat.find covered, (Nat.find_spec covered).1,
    lt_of_lt_of_le (Nat.find_spec covered).1 small, (Nat.find_spec covered).2, ?_⟩
  intro index earlier pointMatch
  exact Nat.find_min covered earlier
    ⟨lt_trans earlier (Nat.find_spec covered).1, pointMatch⟩

/-- The actual iteration record contains its terminal state and each real round path. -/
def loopRecord (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) ×
      (loop (model := model) modulus curveA generator target scratch).Path :=
  let record :=
    roundRecord (environment := environment) spec modulus curveA generator target scratch
  let step := fun state => (record state).1
  (step^[scanBound capacity] before,
    fun index : Fin (scanBound capacity) => (record (step^[index.val] before)).2)

/-- Sequential records follow actual initialization, iteration, and final packing. -/
def bodyRecord (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (body (model := model) modulus curveA generator target scratch output).Path :=
  Circuit.sequenceRecord (initialization scratch)
    ((loop modulus curveA generator target scratch).seq
      (Finish.into (read scratch.found) (read scratch.counter) output))
    (Circuit.preserveHiddenRecord (initializationRecord (environment := environment) scratch))
    (Circuit.sequenceRecord (loop modulus curveA generator target scratch)
      (Finish.into (read scratch.found) (read scratch.counter) output)
      (loopRecord (environment := environment) spec modulus curveA generator target scratch)
      (Circuit.preserveHiddenRecord (Finish.record (environment := environment)
        (read scratch.found) (read scratch.counter) output)))

/-- The complete actual body preserves arbitrary Reference blocks and all incoming history. -/
lemma body_execute (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (body (model := model) modulus curveA generator target scratch output).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := bodyRecord (environment := environment) spec modulus curveA generator target
          scratch output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord
  · intro reference history _ input
    exact (initialization_execute scratch reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ input
    apply Circuit.execute_sequenceRecord
    · intro reference history _ input
      exact (loop_execute spec modulus curveA generator target scratch reference input).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
    · intro reference history _ input
      exact Finish.into_execute (read scratch.found) (read scratch.counter) output reference input

omit [BitWord.Selected model] in
/-- Packing a true actual match latch writes the same complete scalar word into the output. -/
lemma finishOp_store_of_found (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord capacity))) (store : Store ctx)
    (found : store.read (read scratch.found) = .bit true) :
    store.applyOp (finishOp scratch output) =
      store.write output (.optionSome (store.read (read scratch.counter))) := by
  change store.write output (CShape.packOption
    (.product (store.read (read scratch.found)) (store.read (read scratch.counter)))) = _
  rw [found]
  rfl

/-- A subgroup target within the stored small order is returned by the actual scan and pack. -/
lemma bodyRecord_solution (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef outer (.unsignedWord (width + 1)))
    (curveA : CInputRef outer (.unsignedWord width))
    (generator target : CInputRef outer (PointShape width))
    (order : CInputRef outer (.unsignedWord (capacity + 1)))
    (output : CWriteRef outer (.option (.unsignedWord outputWidth)))
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) (source : Store outer)
    (before : Store ctx × model.HiddenState) (reads : transport.ReadsAs source before.1)
    (actualModulus : (source.read (read modulus)).toNat = curve.field.modulus)
    (actualA : source.read curveA = Add.Native.doublingCurveAWord curve)
    (generatorPoint goal : ClassicalAlgorithms.EllipticCurve.Point curve)
    (actualGenerator : PointRepresents curve (source.read generator) generatorPoint)
    (actualTarget : PointRepresents curve (source.read target) goal)
    (small : (source.read order).toNat ≤ scanBound capacity)
    (covered : ∃ index < (source.read order).toNat, index • generatorPoint = goal)
    (outputFits : capacity ≤ outputWidth) :
    ∃ scalar < (source.read order).toNat,
      (CShape.wordOfNat outputWidth scalar).toNat = scalar ∧ scalar • generatorPoint = goal ∧
      transport.ReadsAs (source.write output (.optionSome (CShape.wordOfNat outputWidth scalar)))
        (bodyRecord (environment := environment) curve.field (transport.liftWrite modulus)
          (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
          (scratchOfCells cells) (transport.liftWrite output) before).1.1 := by
  obtain ⟨first, belowOrder, within, pointMatch, earlier⟩ :=
    exists_firstMatch curve generatorPoint goal (source.read order).toNat small covered
  have scanned := loop_firstMatch (environment := environment) curve modulus curveA generator
    target cells transport separated source before reads actualModulus actualA generatorPoint goal
    actualGenerator actualTarget first within pointMatch earlier
  let scratch := scratchOfCells cells
  let initial := ((initializationRecord (environment := environment) scratch before.1).1, before.2)
  let after := (loopRecord (environment := environment) curve.field (transport.liftWrite modulus)
    (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
    scratch initial).1
  have retained : transport.ReadsAs source after.1 := scanned.1
  have found : after.1.read (read scratch.found) = .bit true := scanned.2.1
  have scalar : after.1.read (read scratch.counter) = CShape.wordOfNat capacity first :=
    scanned.2.2
  have fitsCursor : first < 2 ^ capacity :=
    lt_of_lt_of_le within (Nat.min_le_right _ _)
  have fitsOutput : first < 2 ^ outputWidth :=
    lt_of_lt_of_le fitsCursor (Nat.pow_le_pow_right (by decide) outputFits)
  refine ⟨first, belowOrder, ?_, pointMatch, ?_⟩
  · exact (CShape.wordOfNat_val outputWidth first).trans (Nat.mod_eq_of_lt fitsOutput)
  · change transport.ReadsAs
      (source.write output (.optionSome (CShape.wordOfNat outputWidth first)))
      (Finish.record (environment := environment) (read scratch.found) (read scratch.counter)
        (transport.liftWrite output) after.1).1
    rw [Finish.record_store, found, scalar, Finish.resize_wordOfNat fitsCursor]
    exact transport.workspaceTransport_readsAs_write retained output _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
