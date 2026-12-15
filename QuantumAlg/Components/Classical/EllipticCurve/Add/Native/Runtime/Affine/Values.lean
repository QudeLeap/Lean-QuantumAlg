/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Execution
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Affine.Values
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.RuntimeValues

/-!
# Exact writes of each actual stored-parameter affine stage

Each fixed stage returns the original finite arithmetic update when its
incoming store contains the actual specified modulus. This theorem alone does
not supply that guard at later stages: the caller must prove preservation
through the real chronological stores and discharge lexical separation.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular Modular.NativePower

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The real stored-p children perform the original closed updates on their incoming store. -/
lemma affineStageRecord_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 9) (before : Store ctx × model.HiddenState)
    (represents : (before.1.read (classifierRead modulus)).toNat = spec.modulus) :
    (affineStageRecord (environment := environment) spec modulus leftX rightX leftY numerator
      denominator scratch output index before).1.1 =
      Add.Native.affineStageStore spec leftX rightX leftY numerator denominator scratch output
        index before.1 := by
  rcases before with ⟨store, hidden⟩
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.coefficientIntoWordStep_store spec denominator
      (classifierRead modulus) scratch.coefficient store hidden represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeMultiplyStep_store spec numerator
      (classifierRead scratch.coefficient) (classifierRead modulus) scratch.slope store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeMultiplyStep_store spec (classifierRead scratch.slope)
      (classifierRead scratch.slope) (classifierRead modulus) scratch.slopeSquared store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeSubStep_store spec (classifierRead scratch.slopeSquared)
      leftX modulus scratch.xPartial store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeSubStep_store spec (classifierRead scratch.xPartial)
      rightX modulus scratch.xOutput store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeSubStep_store spec leftX (classifierRead scratch.xOutput)
      modulus scratch.xDifference store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeMultiplyStep_store spec (classifierRead scratch.slope)
      (classifierRead scratch.xDifference) (classifierRead modulus) scratch.yProduct store
      represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [affineStageRecord, Add.Native.affineStageStore]
    exact Field.Native.Shared.runtimeSubStep_store spec (classifierRead scratch.yProduct)
      leftY modulus scratch.yOutput store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · rfl
  exact Fin.elim0 index

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
