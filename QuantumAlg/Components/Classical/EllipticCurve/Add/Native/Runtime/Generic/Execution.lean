/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Chronology
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Generic.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.RuntimeValues

/-!
# Actual stored-modulus generic prefix and complete body

The real numerator and denominator subtractions thread their returned Stores
into the same actual affine caller. The initial p-word remains unchanged by
typed-key separation. Only internally allocated prefix words need separation;
no canonical operand, prime modulus or caller-reference separation is added.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The same actual records are sequenced in their real execution order. -/
def genericBodyStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (genericBody (model := model) modulus leftX leftY rightX rightY numerator denominator
        output).Path :=
  Circuit.sequenceRecord _ _
    (Circuit.preserveHiddenRecord
      (Field.Native.Shared.subIntoWordStep (environment := environment) rightY leftY modulus
        numerator))
    (Circuit.sequenceRecord _ _
      (Circuit.preserveHiddenRecord
        (Field.Native.Shared.subIntoWordStep (environment := environment) rightX leftX modulus
          denominator))
      (affineIntoStep (environment := environment) spec modulus leftX rightX leftY
        (classifierRead numerator) (classifierRead denominator) output))

/-- Complete CQ execution retains arbitrary quantum references, service state and histories. -/
lemma genericBody_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (genericBody (model := model) modulus leftX leftY rightX rightY numerator denominator
      output).execute environment Reference state = state.mapClassical (fun entry =>
        let result := genericBodyStep (environment := environment) spec modulus leftX leftY
          rightX rightY numerator denominator output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord (environment := environment) _ _ _ _
  · exact Field.Native.Shared.sharedSubIntoWord_execute _ _ _ _
  · apply Circuit.execute_sequenceRecord (environment := environment) _ _ _ _
    · exact Field.Native.Shared.sharedSubIntoWord_execute _ _ _ _
    · exact affineInto_execute _ _ _ _ _ _ _ _

/-- Both real prefix writes precede the exact raw finite result in the complete Store. -/
lemma genericBodyStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (separate : Add.Native.GenericSeparation leftX leftY rightX rightY numerator denominator)
    (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (genericBodyStep (environment := environment) spec modulus leftX leftY rightX rightY
      numerator denominator output (store, hidden)).1.1 =
      ((store.write numerator (Field.Native.subtractionWord spec
        (store.read rightY) (store.read leftY))).write denominator
          (Field.Native.subtractionWord spec (store.read rightX) (store.read leftX))).write output
            (Add.Native.affineOutputValue spec (store.read leftX) (store.read rightX)
              (store.read leftY)
              (Field.Native.subtractionWord spec (store.read rightY) (store.read leftY))
              (Field.Native.subtractionWord spec (store.read rightX) (store.read leftX))) := by
  have nx := separate.numerator leftX (by simp)
  have ny := separate.numerator leftY (by simp)
  have nr := separate.numerator rightX (by simp)
  have dx := separate.denominator leftX (by simp)
  have dy := separate.denominator leftY (by simp)
  have dr := separate.denominator rightX (by simp)
  have dn := Ne.symm separate.distinct
  have afterNumerator :
      ((store.write numerator (Field.Native.subtractionWord spec
        (store.read rightY) (store.read leftY))).read (classifierRead modulus)).toNat =
          spec.modulus := by
    rw [write_word_preserves_modulus (model := model)]
    exact represents
  have afterDenominator :
      (((store.write numerator (Field.Native.subtractionWord spec
        (store.read rightY) (store.read leftY))).write denominator
          (Field.Native.subtractionWord spec
            ((store.write numerator (Field.Native.subtractionWord spec
              (store.read rightY) (store.read leftY))).read rightX)
            ((store.write numerator (Field.Native.subtractionWord spec
              (store.read rightY) (store.read leftY))).read leftX))).read
                (classifierRead modulus)).toNat = spec.modulus := by
    rw [write_word_preserves_modulus (model := model)]
    exact afterNumerator
  rw [genericBodyStep, Circuit.sequenceRecord_store, Circuit.sequenceRecord_store]
  dsimp only [Circuit.preserveHiddenRecord]
  rw [Field.Native.Shared.runtimeSubStep_store spec rightY leftY modulus numerator store
    represents]
  rw [Field.Native.Shared.runtimeSubStep_store spec rightX leftX modulus denominator _
    afterNumerator]
  rw [affineIntoStep_store spec modulus leftX rightX leftY (classifierRead numerator)
    (classifierRead denominator) output _ hidden afterDenominator]
  simp only [classifierRead, Store.read_write_same,
    Store.read_write_of_not_mem_storageKeys _ numerator _ leftX nx,
    Store.read_write_of_not_mem_storageKeys _ numerator _ leftY ny,
    Store.read_write_of_not_mem_storageKeys _ numerator _ rightX nr,
    Store.read_write_of_not_mem_storageKeys _ denominator _ leftX dx,
    Store.read_write_of_not_mem_storageKeys _ denominator _ leftY dy,
    Store.read_write_of_not_mem_storageKeys _ denominator _ rightX dr,
    Store.read_write_other _ denominator numerator.toCStorageRef _ dn]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
