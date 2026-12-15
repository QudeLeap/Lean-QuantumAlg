/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Record

/-!
# Complete actual stored-parameter doubling records

The actual seven children use their predecessors' returned Store and service
state. The curve coefficient is copied from its real input word by one native
instruction. All reductions read the stored p-word, and the shared affine
tail uses the same actual record. This is a classical construction; no quantum
doubling arm or mathematical group-value conclusion is introduced here.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular Modular.NativePower

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Each original child contributes its actual full-state record, including the paid a-word copy. -/
def doublingStageRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7) : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) ×
        (doublingStage (model := model) modulus curveA pointX pointY scratch output
          index).Path := by
  refine Fin.cases (Circuit.preserveHiddenRecord (scopedMultiplyStep (model := model)
    pointX pointX (classifierRead modulus) scratch.xSquared)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.Shared.addIntoWordStep (environment := environment)
      (classifierRead scratch.xSquared) (classifierRead scratch.xSquared)
      (classifierRead modulus) scratch.doubledXSquared)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.Shared.addIntoWordStep (environment := environment)
      (classifierRead scratch.doubledXSquared) (classifierRead scratch.xSquared)
      (classifierRead modulus) scratch.tripledXSquared)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord (BitWord.instructionStep (execution := model)
    (.wordUnary .copy width ctx curveA scratch.a))) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.Shared.addIntoWordStep (environment := environment)
      (classifierRead scratch.tripledXSquared) (classifierRead scratch.a)
      (classifierRead modulus) scratch.numerator)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.Shared.addIntoWordStep (environment := environment) pointY pointY
      (classifierRead modulus) scratch.denominator)) (fun index => ?_) index
  refine Fin.cases (affineIntoStep (environment := environment) spec modulus pointX pointX pointY
    (classifierRead scratch.numerator) (classifierRead scratch.denominator) output)
    (fun index => ?_) index
  exact Fin.elim0 index

/-- Every real doubling child retains the complete original quantum-reference and history blocks. -/
lemma doublingStage_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (doublingStage (model := model) modulus curveA pointX pointY scratch output index).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := doublingStageRecord (environment := environment) spec modulus curveA
          pointX pointY scratch output index (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact nativePower_scopedMultiply_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.Shared.sharedAddIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.Shared.sharedAddIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
      _ state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.Shared.sharedAddIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.Shared.sharedAddIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact affineInto_execute _ _ _ _ _ _ _ _ Reference state
  exact Fin.elim0 index

/-- The seven original children are recorded on their actual chronological predecessor states. -/
def doublingBodyStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (doublingBody (model := model) modulus curveA pointX pointY scratch output).Path :=
  Circuit.forRangeRecord 7 (doublingStage modulus curveA pointX pointY scratch output)
    (doublingStageRecord (environment := environment) spec modulus curveA pointX pointY scratch
      output)

/-- Complete actual body execution uses those same seven records and all their child paths. -/
lemma doublingBody_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (doublingBody (model := model) modulus curveA pointX pointY scratch output).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := doublingBodyStep (environment := environment) spec modulus curveA pointX
          pointY scratch output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_forRangeRecord (environment := environment) 7
    (doublingStage modulus curveA pointX pointY scratch output)
    (doublingStageRecord (environment := environment) spec modulus curveA pointX pointY scratch
      output)
    (doublingStage_execute spec modulus curveA pointX pointY scratch output) Reference state

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
