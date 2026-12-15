/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Correctness
import all QuantumAlg.Components.Classical.Modular.NativePower.ScopedLaws
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Record

/-!
# Actual stored-parameter affine execution

The fixed nine children consume the real stores returned by their predecessors.
Every field operation reads the actual shared modulus reference. The full-state
record includes lexical allocation, arbitrary quantum references and history.
The semantic modulus specification only selects the total coefficient record;
it is absent from the program constructor. This bridge does not yet prove the
mathematical affine values or an endpoint success theorem.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular Modular.NativePower

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Each original stage returns its own certified actual complete Store and native path. -/
def affineStageRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 9) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (affineStage (model := model) modulus leftX rightX leftY numerator denominator scratch output
        index).Path := by
  refine Fin.cases (Field.Native.Shared.coefficientIntoWordStep (environment := environment) spec
    denominator (classifierRead modulus) scratch.coefficient)
    (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := scopedMultiplyStep numerator
      (classifierRead scratch.coefficient) (classifierRead modulus) scratch.slope before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := scopedMultiplyStep (classifierRead scratch.slope)
      (classifierRead scratch.slope) (classifierRead modulus) scratch.slopeSquared before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := Field.Native.Shared.subIntoWordStep (environment := environment) (classifierRead
      scratch.slopeSquared)
      leftX modulus scratch.xPartial before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := Field.Native.Shared.subIntoWordStep (environment := environment) (classifierRead
      scratch.xPartial)
      rightX modulus scratch.xOutput before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := Field.Native.Shared.subIntoWordStep (environment := environment) leftX
      (classifierRead scratch.xOutput)
      modulus scratch.xDifference before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := scopedMultiplyStep (classifierRead scratch.slope)
      (classifierRead scratch.xDifference) (classifierRead modulus) scratch.yProduct before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let result := Field.Native.Shared.subIntoWordStep (environment := environment) (classifierRead
      scratch.yProduct)
      leftY modulus scratch.yOutput before.1
    ((result.1, before.2), result.2)) (fun index => ?_) index
  refine Fin.cases (fun before =>
    let raw : CInputRef ctx (PointEquality.RawPointShape width) :=
      .product (classifierRead scratch.tag)
      (.product (classifierRead scratch.xOutput) (classifierRead scratch.yOutput))
    ((repackStore raw output before.1, before.2),
      (BitWord.instructionStep (execution := model) (repackOp raw output) before.1).2))
    (fun index => ?_) index
  exact Fin.elim0 index

/-- Actual stages retain every complete quantum-reference block and original history. -/
lemma affineStage_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 9) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (affineStage (model := model) modulus leftX rightX leftY numerator denominator scratch output
      index).execute environment
      Reference state = state.mapClassical (fun entry =>
        let result := affineStageRecord (environment := environment) spec modulus leftX rightX leftY
          numerator denominator scratch output
          index (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact Field.Native.Shared.coefficientIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact nativePower_scopedMultiply_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact nativePower_scopedMultiply_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact Field.Native.Shared.sharedSubIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact Field.Native.Shared.sharedSubIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact Field.Native.Shared.sharedSubIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact nativePower_scopedMultiply_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact Field.Native.Shared.sharedSubIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStage, affineStageRecord]
    exact repackRawInto_execute _ _ Reference state
  exact Fin.elim0 index

/-- Actual predecessor stores are threaded through the entire original nine-stage tail. -/
def affineBodyStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (affineBody (model := model) modulus leftX rightX leftY numerator denominator scratch
        output).Path :=
  Circuit.forRangeRecord 9
    (affineStage (model := model) modulus leftX rightX leftY numerator denominator scratch output)
    (affineStageRecord (environment := environment) spec modulus leftX rightX leftY numerator
      denominator scratch output)

/-- Full actual tail execution follows the same certified sequential store record. -/
lemma affineBody_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (affineBody (model := model) modulus leftX rightX leftY numerator denominator scratch
      output).execute environment
      Reference state = state.mapClassical (fun entry =>
        let result := affineBodyStep (environment := environment) spec modulus leftX rightX leftY
          numerator denominator scratch output
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_forRangeRecord (environment := environment) 9
    (affineStage (model := model) modulus leftX rightX leftY numerator denominator scratch output)
    (affineStageRecord (environment := environment) spec modulus leftX rightX leftY numerator
      denominator scratch output)
    (affineStage_execute spec modulus leftX rightX leftY numerator denominator scratch output)
      Reference state

/-- Every actual allocation and release participates in the complete original affine execution. -/
lemma affineInto_actualRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (affineInto (model := model) modulus leftX rightX leftY numerator denominator output).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (affineInto (model := model) modulus leftX rightX leftY numerator denominator
          output).execute environment
          Reference state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply withCellsFrom_hasRecord (environment := environment) (Transport.id ctx) (affineShapes width)
    (fun cells _ transport _ => affineBody (model := model) (transport.liftWrite modulus)
      (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output))
  intro inner cells distinct transport separated
  exact ⟨affineBodyStep (environment := environment) spec (transport.liftWrite modulus)
    (transport.liftInput leftX)
    (transport.liftInput rightX)
    (transport.liftInput leftY) (transport.liftInput numerator) (transport.liftInput denominator)
    (affineScratch cells) (transport.liftWrite output), affineBody_execute _ _ _ _ _ _ _ _ _⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
