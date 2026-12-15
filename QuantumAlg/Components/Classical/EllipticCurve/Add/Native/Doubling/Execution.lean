/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Affine.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Add.Semantics
import all QuantumAlg.Components.Classical.ConstantWord.Store

/-!
# Actual original doubling-stage execution

Each original component runs on the actual predecessor Store and contributes
its own native path. The complete quantum reference and prior history are
retained by the same real seven-stage program and its lexical allocation.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open ClassicalAlgorithms.EllipticCurve

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Each actual prefix instruction or original tail contributes its real full Store and path. -/
def doublingStageRecord (spec : CurveSpec width)
    (pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7) : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) ×
        (doublingStage spec pointX pointY scratch output index).Path := by
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.mulIntoWordStep spec.field pointX pointX scratch.xSquared))
    (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.addIntoWordStep (environment := environment) spec.field (classifierRead
      scratch.xSquared)
      (classifierRead scratch.xSquared) scratch.doubledXSquared)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.addIntoWordStep (environment := environment) spec.field (classifierRead
      scratch.doubledXSquared)
      (classifierRead scratch.xSquared) scratch.tripledXSquared)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord (ConstantWord.foldStep scratch.a
    (List.ofFn (ConstantWord.constantBits width (doublingCurveAWord spec).toNat))))
    (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.addIntoWordStep (environment := environment) spec.field (classifierRead
      scratch.tripledXSquared)
      (classifierRead scratch.a) scratch.numerator)) (fun index => ?_) index
  refine Fin.cases (Circuit.preserveHiddenRecord
    (Field.Native.addIntoWordStep (environment := environment) spec.field pointY pointY
      scratch.denominator))
    (fun index => ?_) index
  refine Fin.cases (affineIntoStep (environment := environment) spec.field pointX pointX pointY
    (classifierRead scratch.numerator)
    (classifierRead scratch.denominator) output) (fun index => ?_) index
  exact Fin.elim0 index

/-- Every actual stage preserves the complete quantum-reference block and original history. -/
lemma doublingStage_execute (spec : CurveSpec width)
    (pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (doublingStage spec pointX pointY scratch output index).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := doublingStageRecord (environment := environment) spec pointX pointY
          scratch output index
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.mulIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.addIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.addIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact ConstantWord.constantWord_fold_execute _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.addIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact Field.Native.addIntoWord_execute _ _ _ _ Reference state
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStage, doublingStageRecord]
    exact affineInto_execute _ _ _ _ _ _ _ Reference state
  exact Fin.elim0 index

/-- Actual chronological Store and native paths of the complete original doubling body. -/
def doublingBodyStep (spec : CurveSpec width)
    (pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (doublingBody spec pointX pointY scratch output).Path :=
  Circuit.forRangeRecord 7 (doublingStage spec pointX pointY scratch output)
    (doublingStageRecord (environment := environment) spec pointX pointY scratch output)

/-- The actual original seven-call sequence follows that same complete execution record. -/
lemma doublingBody_execute (spec : CurveSpec width)
    (pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (doublingBody spec pointX pointY scratch output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := doublingBodyStep (environment := environment) spec pointX pointY scratch
          output
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_forRangeRecord (environment := environment) 7 (doublingStage spec pointX pointY
    scratch output)
    (doublingStageRecord (environment := environment) spec pointX pointY scratch output)
    (doublingStage_execute spec pointX pointY scratch output) Reference state

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native
