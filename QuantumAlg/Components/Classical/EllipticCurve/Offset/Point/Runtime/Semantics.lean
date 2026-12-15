/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Caller
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.StateKernel.Post
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store

/-!
# Complete stochastic records of the paid runtime offset point

The original uniform sample determines the scalar actually written by the native
sampler. The existing complete supplied-input scalar record computes its multiple
of the original generator, and the final paid unpack writes that exact point.
The equation preserves arbitrary reference systems, hidden service results,
subnormalized input mass and all actual paths while releasing private cells.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

open Execution ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {environment : model.Environment}
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- This proof-side value is the word produced by the sampler's actual native arithmetic. -/
def sampledScalar (order : CShape.Word (capacity + 1)) (sample : CShape.Value (.bits capacity)) :
    CShape.Word capacity :=
  OffsetSampler.Native.arithmeticValue capacity order (OffsetSampler.Native.decodedWord sample)

/-- The mathematical value describes the computed point without selecting executable code. -/
def sampledPoint (witness : EllipticCurve.Input.Witness width capacity)
    (order : CShape.Word (capacity + 1)) (sample : CShape.Value (.bits capacity)) :
    CShape.Value (PointShape width) :=
  encodePoint witness.curve
    ((sampledScalar order sample).toNat • witness.instanceData.basePoint.toMathlib)

/-- Every actual draw retains the full scalar and unpack records on its real intermediate store. -/
lemma body_sampleRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (scalarFree : (scalarCell cells).key ∉ input.storageKeys)
    (pointFree : (pointCell cells).key ∉ input.storageKeys)
    (distinct : (pointCell cells).key ≠ (scalarCell cells).key) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store ctx × model.HiddenState) × (body (model := model) input cells output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (body (model := model) input cells output).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
            (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        let order := before.1.read (EllipticCurve.Input.orderRef input)
        let point := sampledPoint witness order sample
        (step before sample).1.1 =
          ((before.1.write (scalarCell cells) (sampledScalar order sample)).write
            (pointCell cells) point).write output
              (CShape.unpackEllipticCurvePoint width point) := by
  obtain ⟨sampleStep, sampleEquation, sampleCorrect⟩ :=
    OffsetSampler.Native.into_hasSampleRecord (model := model) (environment := environment)
      (EllipticCurve.Input.orderRef input) (scalarCell cells)
  obtain ⟨multiplyStep, multiplyEquation, multiplyCorrect⟩ :=
    ScalarMul.Native.Runtime.Input.into_solutionRecord (model := model)
      (environment := environment) witness input (Add.Native.classifierRead (scalarCell cells))
      (pointCell cells) pointFree
      (by simpa only [Add.Native.classifierRead, CInputRef.storageKeys,
        List.mem_singleton] using distinct)
  let step := fun (before : Store ctx × model.HiddenState)
      (sample : CShape.Value (.bits capacity)) =>
    let sampled := sampleStep before.1 sample
    let multiplied := multiplyStep (sampled.1, before.2)
    let finished := BitWord.instructionStep (execution := model) (finishOp cells output)
      multiplied.1.1
    ((finished.1, multiplied.1.2), (sampled.2, (multiplied.2, finished.2)))
  refine ⟨step, ?_, ?_⟩
  · intro reference history historyFinite initial
    change (Circuit.seq (OffsetSampler.Native.into (model := model)
      (EllipticCurve.Input.orderRef input) (scalarCell cells))
      (Circuit.seq (ScalarMul.Native.Runtime.Input.into input
        (Add.Native.classifierRead (scalarCell cells)) (pointCell cells))
        (BitWord.instruction (execution := model) (finishOp cells output)))).execute
          environment reference initial = _
    rw [Circuit.execute_seq, sampleEquation, Circuit.execute_seq,
      multiplyEquation, BitWord.bitWord_instruction_execute]
    dsimp only [State.mapHistory]
    simp only [ExecutionState.executionState_mapClassical_comp_instances
      (result := inferInstance), Function.comp_def]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro before sample validInput
    let sampled := sampleStep before.1 sample
    have sampleStore : sampled.1 = before.1.write (scalarCell cells)
        (sampledScalar (before.1.read (EllipticCurve.Input.orderRef input)) sample) :=
      sampleCorrect before.1 sample
    have validSampled : EllipticCurve.Input.valid witness (sampled.1.read input) := by
      rw [sampleStore, Store.read_write_of_not_mem_storageKeys _ _ _ _ scalarFree]
      exact validInput
    have scalarValue : sampled.1.read (Add.Native.classifierRead (scalarCell cells)) =
        sampledScalar (before.1.read (EllipticCurve.Input.orderRef input)) sample := by
      rw [sampleStore]
      exact Store.read_write_same _ _ _
    have multiplied := multiplyCorrect (sampled.1, before.2) validSampled
    rw [scalarValue] at multiplied
    change ((multiplyStep (sampled.1, before.2)).1.1.applyOp (finishOp cells output)) = _
    rw [multiplied]
    change ((sampled.1.write (pointCell cells)
      (sampledPoint witness (before.1.read (EllipticCurve.Input.orderRef input)) sample)).write
        output (CShape.unpackEllipticCurvePoint width
          ((sampled.1.write (pointCell cells)
            (sampledPoint witness (before.1.read (EllipticCurve.Input.orderRef input)) sample)).read
              (Add.Native.classifierRead (pointCell cells))))) = _
    simp only [Add.Native.classifierRead, Store.read_write_same, sampleStore]

/-- Actual lexical release returns exactly the original caller with its raw output updated. -/
lemma into_sampleRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store ctx × model.HiddenState) × (into (model := model) input output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) input output).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
            (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        (step before sample).1.1 = before.1.write output
          (CShape.unpackEllipticCurvePoint width
            (sampledPoint witness (before.1.read
              (EllipticCurve.Input.orderRef input)) sample)) := by
  apply withCells_sampleStateRecord_post (BitWord.Random.uniformBits capacity) environment ctx
    (shapes width capacity)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput input) cells (transport.liftWrite output))
    (fun sample before after => EllipticCurve.Input.valid witness (before.read input) →
      after = before.write output (CShape.unpackEllipticCurvePoint width
        (sampledPoint witness (before.read (EllipticCurve.Input.orderRef input)) sample)))
  intro inner cells distinct transport separated
  have scalarFree : (scalarCell cells).key ∉ (transport.liftInput input).storageKeys :=
    Cells.workspaceCells_cellAt_transport_avoids cells transport separated input
      ⟨0, by change 0 < 2; decide⟩
  have pointFree : (pointCell cells).key ∉ (transport.liftInput input).storageKeys :=
    Cells.workspaceCells_cellAt_transport_avoids cells transport separated input
      ⟨1, by change 1 < 2; decide⟩
  have cellDistinct : (pointCell cells).key ≠ (scalarCell cells).key := by
    intro same
    have indices := workspaceCells_cellAt_key_injective cells distinct same
    exact (by decide : (1 : Fin 2) ≠ 0) indices
  obtain ⟨step, equation, correct⟩ := body_sampleRecord (model := model)
    (environment := environment) witness (transport.liftInput input) cells
    (transport.liftWrite output) scalarFree pointFree cellDistinct
  refine ⟨step, equation, ?_⟩
  intro source before hidden sample reads
  refine ⟨transport.restrict (step (before, hidden) sample).1.1, ?_,
    transport.workspaceTransport_restrict_readsAs _⟩
  intro validInput
  have validBefore : EllipticCurve.Input.valid witness
      (before.read (transport.liftInput input)) := by
    rw [reads input]
    exact validInput
  rw [correct (before, hidden) sample validBefore,
    transport.workspaceTransport_restrict_write]
  have scratchReads : transport.ReadsAs source
      ((before.write (scalarCell cells)
        (sampledScalar (before.read (EllipticCurve.Input.orderRef
          (transport.liftInput input))) sample)).write (pointCell cells)
            (sampledPoint witness (before.read (EllipticCurve.Input.orderRef
              (transport.liftInput input))) sample)) := by
    intro shape other
    have pointSeparate : (pointCell cells).key ∉ (transport.liftInput other).storageKeys :=
      Cells.workspaceCells_cellAt_transport_avoids cells transport separated other
        ⟨1, by change 1 < 2; decide⟩
    have scalarSeparate : (scalarCell cells).key ∉ (transport.liftInput other).storageKeys :=
      Cells.workspaceCells_cellAt_transport_avoids cells transport separated other
        ⟨0, by change 0 < 2; decide⟩
    rw [Store.read_write_of_not_mem_storageKeys _ (pointCell cells) _ _ pointSeparate,
      Store.read_write_of_not_mem_storageKeys _ (scalarCell cells) _ _ scalarSeparate]
    exact reads other
  rw [transport.workspaceTransport_readsAs_restrict_iff.mp scratchReads]
  change source.write output (CShape.unpackEllipticCurvePoint width
    (sampledPoint witness
      (before.read (transport.liftInput (EllipticCurve.Input.orderRef input))) sample)) = _
  rw [reads (EllipticCurve.Input.orderRef input)]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
