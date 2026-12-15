/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Validity
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write
import all QuantumAlg.Core.Execution.Retained.Composition

/-!
# Complete scalar-multiple records from actual supplied data

The input certificate interprets stored p, a, and G; it never selects code.
The scalar is the value actually read from its caller cell. Fresh retention
derives operand separation, and the interpreter equation retains the complete
reference system, hidden state, history, and actual allocation and operation paths.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input

open Execution ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {environment : model.Environment}
  {ctx : RuntimeCtx model.kind} {width capacity scalarWidth : Nat}

/-- Paid loading and the actual scalar fold return exactly one canonical point write. -/
lemma into_solutionRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (inputFree : output.key ∉ input.storageKeys) (scalarFree : output.key ∉ scalar.storageKeys) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (into (model := model) input scalar output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) input scalar output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        EllipticCurve.Input.valid witness (before.1.read input) →
        (record before).1.1 = before.1.write output
          (encodePoint witness.curve
            ((before.1.read scalar).toNat • witness.instanceData.basePoint.toMathlib)) := by
  apply withCells_actualRecord_post environment ctx (modulusShapes width)
    (fun cells _ transport _ => body (transport.liftInput input) cells.head.ref
      (transport.liftInput scalar) (transport.liftWrite output))
    (fun source returned => EllipticCurve.Input.valid witness (source.read input) →
      returned = source.write output (encodePoint witness.curve
        ((source.read scalar).toNat • witness.instanceData.basePoint.toMathlib)))
  intro inner cells distinct transport separated
  let supplied := transport.liftInput input
  let modulus := cells.head.ref
  let actualScalar := transport.liftInput scalar
  let result := transport.liftWrite output
  let fold := Runtime.scalarInto (model := model) modulus
    (EllipticCurve.Input.coefficientARef supplied) (scalarBits actualScalar)
    (EllipticCurve.Input.generatorRef supplied) result
  let foldRecord := Runtime.scalarStep (model := model) (environment := environment)
    witness.curve.field modulus (EllipticCurve.Input.coefficientARef supplied)
    (scalarBits actualScalar) (EllipticCurve.Input.generatorRef supplied) result
  let copyOp := loadOp supplied modulus
  let loader := BitWord.instruction (execution := model) copyOp
  let loaderRecord := Circuit.preserveHiddenRecord
    (BitWord.instructionStep (execution := model) copyOp)
  let record := Circuit.sequenceRecord loader fold loaderRecord foldRecord
  refine ⟨record, Circuit.execute_sequenceRecord loader fold environment
    loaderRecord foldRecord (by
      intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute copyOp environment initial)
    (Runtime.scalarInto_execute witness.curve.field modulus _ _ _ result), ?_⟩
  intro source before reads
  refine ⟨transport.restrict (record before).1.1, ?_,
    transport.workspaceTransport_restrict_readsAs _⟩
  intro validInput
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
  have loadedModulus : loaded.1.read (Add.Native.classifierRead modulus) =
      before.1.read (EllipticCurve.Input.modulusRef supplied) :=
    Store.read_applyOp_output before.1 copyOp
  have actualModulus : (loaded.1.read (Add.Native.classifierRead modulus)).toNat =
      witness.curve.field.modulus := by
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
  have suppliedFree : result.key ∉ supplied.storageKeys := by
    change (transport.liftWrite output).key ∉ (transport.liftInput input).storageKeys
    rw [transport.liftWrite_key, transport.liftInput_storageKeys]
    exact inputFree
  have actualScalarFree : result.key ∉ actualScalar.storageKeys := by
    change (transport.liftWrite output).key ∉ (transport.liftInput scalar).storageKeys
    rw [transport.liftWrite_key, transport.liftInput_storageKeys]
    exact scalarFree
  have scalarValue := retained scalar
  cases valueEq : source.read scalar with
  | unsignedWord value =>
    have actualValue : loaded.1.read actualScalar = .unsignedWord value :=
      scalarValue.trans valueEq
    have returned := Runtime.scalarStep_store_solution (environment := environment)
      witness.curve modulus (EllipticCurve.Input.coefficientARef supplied)
      (scalarBits actualScalar) (EllipticCurve.Input.generatorRef supplied) result loaded
      ⟨value, witness.instanceData.basePoint.toMathlib⟩ actualModulus actualA
      suppliedFree (scalarBits_separate actualScalar result.key actualScalarFree) suppliedFree
      (by
        intro index
        change ((loaded.1.read actualScalar).wordBitGet index).toBool = _
        rw [actualValue]
        rfl) actualGenerator
    have returnedReads : transport.ReadsAs
        (source.write output (encodePoint witness.curve
          (value.val • witness.instanceData.basePoint.toMathlib))) (record before).1.1 := by
      change transport.ReadsAs _ (foldRecord loaded).1.1
      rw [returned]
      exact transport.workspaceTransport_readsAs_write retained output _
    simpa only [valueEq, CShape.Value.toNat] using
      transport.workspaceTransport_readsAs_restrict_iff.mp returnedReads

/-- Fresh retention supplies all separation and returns the complete original caller frame. -/
lemma retained_solutionRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth)) :
    ∃ record : Store ctx × model.HiddenState →
        (Store (resultCtx ctx width) × model.HiddenState) ×
          (retained (model := model) input scalar).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (retained (model := model) input scalar).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        EllipticCurve.Input.valid witness (before.1.read input) →
        (record before).1.1 =
          (before.1.pushRetained ctx.canonicalFreshKey (PointShape width)
            ctx.canonicalFreshKey_fresh).write (resultRef ctx width)
            (encodePoint witness.curve
              ((before.1.read scalar).toNat • witness.instanceData.basePoint.toMathlib)) := by
  let liftedInput := input.underRetained ctx.canonicalFreshKey (PointShape width)
    ctx.canonicalFreshKey_fresh
  let liftedScalar := scalar.underRetained ctx.canonicalFreshKey (PointShape width)
    ctx.canonicalFreshKey_fresh
  obtain ⟨bodyRecord, equation, correct⟩ := into_solutionRecord
    (model := model) (environment := environment) witness liftedInput liftedScalar
    (resultRef ctx width)
    (CInputRef.fresh_not_mem_storageKeys_underRetained input ctx.canonicalFreshKey
      (PointShape width) ctx.canonicalFreshKey_fresh)
    (CInputRef.fresh_not_mem_storageKeys_underRetained scalar ctx.canonicalFreshKey
      (PointShape width) ctx.canonicalFreshKey_fresh)
  let record := fun before : Store ctx × model.HiddenState =>
    let result := bodyRecord (before.1.pushRetained ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh, before.2)
    (result.1, ((), result.2))
  refine ⟨record, ?_, ?_⟩
  · intro reference history historyFinite initial
    exact (Circuit.execute_retain_seq_mapClassical ctx ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh (into liftedInput liftedScalar (resultRef ctx width)) environment
      bodyRecord equation reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro before validInput
    have validLifted : EllipticCurve.Input.valid witness
        ((before.1.pushRetained ctx.canonicalFreshKey (PointShape width)
          ctx.canonicalFreshKey_fresh).read liftedInput) := by
      rw [Store.read_pushRetained_underRetained]
      exact validInput
    have result := correct (before.1.pushRetained ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh, before.2) validLifted
    simpa only [record, liftedScalar, Store.read_pushRetained_underRetained] using result

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input
