/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Validity
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write

/-!
# Actual bounded-search results from valid supplied inputs

The input promise supplies the same finite generator, target and subgroup
order used to interpret the returned scalar. Their existence proofs do not
select executable answers. The complete interpreter record includes the paid
modulus copy, scan, and release, retaining all reference blocks and prior history.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input

open Execution ClassicalWorkspace
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

omit [BitWord.Selected model] in
/-- Valid input supplies a bounded additive representative through its existing subgroup promise. -/
private lemma valid_covered (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) (store : Store ctx)
    (validInput : EllipticCurve.Input.valid witness (store.read input)) :
    ∃ index < (store.read (EllipticCurve.Input.orderRef input)).toNat,
      index • witness.instanceData.basePoint.toMathlib =
        witness.instanceData.targetPoint.toMathlib := by
  rw [EllipticCurve.Input.read_orderRef, EllipticCurve.Input.valid_order witness validInput]
  let : NeZero witness.instanceData.subgroupOrder :=
    ⟨Nat.ne_of_gt witness.instanceData.subgroupOrder_pos⟩
  obtain ⟨index, member⟩ := witness.instanceData.target_mem_span
  refine ⟨index.val, ZMod.val_lt index, ?_⟩
  have power := map_pow (groupPointEquiv witness.curve.curve).mulEquiv
    witness.instanceData.basePoint.toGroupPoint index.val
  change (witness.instanceData.basePoint.toGroupPoint ^ index.val).toMathlib =
    index.val • witness.instanceData.basePoint.toMathlib at power
  exact power.symm.trans (congrArg GroupPoint.toMathlib member)

/-- The actual paid adapter returns a valid scalar and exactly one caller-output write. -/
lemma into_solutionRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (outputFits : capacity ≤ outputWidth) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (into (model := model) input output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) input output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        EllipticCurve.Input.valid witness (before.1.read input) →
        (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ scanBound capacity →
        ∃ scalar < (before.1.read (EllipticCurve.Input.orderRef input)).toNat,
          (CShape.wordOfNat outputWidth scalar).toNat = scalar ∧
          scalar • witness.instanceData.basePoint.toMathlib =
            witness.instanceData.targetPoint.toMathlib ∧
          (record before).1.1 =
            before.1.write output (.optionSome (CShape.wordOfNat outputWidth scalar)) := by
  apply withCells_actualRecord_post environment ctx (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    (fun source returned => EllipticCurve.Input.valid witness (source.read input) →
      (source.read (EllipticCurve.Input.orderRef input)).toNat ≤ scanBound capacity →
      ∃ scalar < (source.read (EllipticCurve.Input.orderRef input)).toNat,
        (CShape.wordOfNat outputWidth scalar).toNat = scalar ∧
        scalar • witness.instanceData.basePoint.toMathlib =
          witness.instanceData.targetPoint.toMathlib ∧
        returned = source.write output (.optionSome (CShape.wordOfNat outputWidth scalar)))
  intro inner cells distinct transport separated
  let supplied := transport.liftInput input
  let modulus := cells.head.ref
  let result := transport.liftWrite output
  let scan := Scan.into (model := model) capacity modulus
    (EllipticCurve.Input.coefficientARef supplied) (EllipticCurve.Input.generatorRef supplied)
    (EllipticCurve.Input.targetRef supplied) result
  obtain ⟨scanRecord, scanEquation, scanCorrect⟩ :=
    Scan.into_solutionRecord (environment := environment) (model := model) witness.curve modulus
      (EllipticCurve.Input.coefficientARef supplied) (EllipticCurve.Input.generatorRef supplied)
      (EllipticCurve.Input.targetRef supplied) (EllipticCurve.Input.orderRef supplied)
      result outputFits
  let copyOp := loadOp supplied modulus
  let loader := BitWord.instruction (execution := model) copyOp
  let loaderRecord := Circuit.preserveHiddenRecord
    (BitWord.instructionStep (execution := model) copyOp)
  let record := Circuit.sequenceRecord loader scan loaderRecord scanRecord
  refine ⟨record, Circuit.execute_sequenceRecord loader scan environment
    loaderRecord scanRecord (by
      intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute copyOp environment initial) scanEquation, ?_⟩
  intro source before reads
  refine ⟨transport.restrict (record before).1.1, ?_,
    transport.workspaceTransport_restrict_readsAs _⟩
  intro validInput small
  let loaded := (loaderRecord before).1
  have retained : transport.ReadsAs source loaded.1 := by
    intro shape other
    have free : modulus.key ∉ (transport.liftInput other).storageKeys := by
      cases cells with
      | cons head tail => exact separated.1 other
    exact (Store.read_applyOp_of_not_mem_storageKeys before.1 copyOp
      (transport.liftInput other) free).trans (reads other)
  have validLoaded : EllipticCurve.Input.valid witness (loaded.1.read supplied) := by
    rw [retained input]
    exact validInput
  have loadedModulus : loaded.1.read (read modulus) =
      before.1.read (EllipticCurve.Input.modulusRef supplied) :=
    Store.read_applyOp_output before.1 copyOp
  have actualModulus : (loaded.1.read (read modulus)).toNat = witness.curve.field.modulus := by
    rw [loadedModulus]
    change (before.1.read
      (transport.liftInput (EllipticCurve.Input.modulusRef input))).toNat = _
    rw [reads (EllipticCurve.Input.modulusRef input), EllipticCurve.Input.read_modulusRef]
    exact EllipticCurve.Input.valid_modulus witness validInput
  have actualA : loaded.1.read (EllipticCurve.Input.coefficientARef supplied) =
      Add.Native.doublingCurveAWord witness.curve := by
    rw [EllipticCurve.Input.read_coefficientARef]
    change loaded.1.read supplied = witness.value at validLoaded
    rw [validLoaded]
    rfl
  have actualGenerator : PointRepresents witness.curve
      (loaded.1.read (EllipticCurve.Input.generatorRef supplied))
      witness.instanceData.basePoint.toMathlib := by
    rw [EllipticCurve.Input.read_generatorRef]
    exact EllipticCurve.Input.valid_generator witness validLoaded
  have actualTarget : PointRepresents witness.curve
      (loaded.1.read (EllipticCurve.Input.targetRef supplied))
      witness.instanceData.targetPoint.toMathlib := by
    rw [EllipticCurve.Input.read_targetRef]
    exact EllipticCurve.Input.valid_target witness validLoaded
  have actualOrder : loaded.1.read (EllipticCurve.Input.orderRef supplied) =
      source.read (EllipticCurve.Input.orderRef input) :=
    retained (EllipticCurve.Input.orderRef input)
  obtain ⟨scalar, belowOrder, fits, solves, returned⟩ :=
    scanCorrect loaded actualModulus actualA witness.instanceData.basePoint.toMathlib
      witness.instanceData.targetPoint.toMathlib actualGenerator actualTarget
      (by simpa only [actualOrder] using small)
      (valid_covered witness supplied loaded.1 validLoaded)
  have returnedReads : transport.ReadsAs
      (source.write output (.optionSome (CShape.wordOfNat outputWidth scalar)))
      (record before).1.1 := by
    change transport.ReadsAs _ (scanRecord loaded).1.1
    rw [returned]
    exact transport.workspaceTransport_readsAs_write retained output _
  exact ⟨scalar, by simpa only [actualOrder] using belowOrder, fits, solves,
    transport.workspaceTransport_readsAs_restrict_iff.mp returnedReads⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input
