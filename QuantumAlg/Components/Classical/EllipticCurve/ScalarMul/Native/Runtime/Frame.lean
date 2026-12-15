/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Semantics

/-!
# The complete caller frame of runtime scalar multiplication

A valid stored modulus is preserved by every addition because the nominal
point destination cannot be the modulus word. Every other structural read
outside that destination likewise keeps its complete value.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

omit [BitWord.Selected model] in
/-- A nominal point cell and an unsigned modulus word have distinct storage identities. -/
lemma accumulator_not_modulus (accumulator : CWriteRef ctx (PointShape width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    accumulator.key ∉ (Add.Native.classifierRead modulus).storageKeys := by
  change accumulator.key ∉ [modulus.key]
  simp only [List.mem_singleton]
  intro same
  have shapes := CStorageRef.storageRef_shape_eq_of_key
    accumulator.toCStorageRef modulus.toCStorageRef same
  cases shapes

private lemma arm_preserves_read (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (bit : CInputRef ctx .bit) (entry : Store ctx × model.HiddenState)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = spec.modulus)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : accumulator.key ∉ observed.storageKeys) :
    (scalarSelectedStep (environment := environment) spec modulus curveA bit point accumulator
      entry).1.1.read observed = entry.1.read observed := by
  rw [scalarSelectedStep_store]
  split
  · exact Add.Native.Runtime.addInto_preserves_read spec modulus curveA _ point accumulator
      entry.1 entry.2 actualModulus observed separate
  · rfl

/-- Each actual doubled-and-selected slot preserves every operand outside its destination. -/
lemma scalarSlotStep_preserves_read (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (entry : Store ctx × model.HiddenState)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = spec.modulus)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : accumulator.key ∉ observed.storageKeys) :
    (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator
      index entry).1.1.read observed = entry.1.read observed := by
  let doubled := (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
    (Add.Native.classifierRead accumulator) (Add.Native.classifierRead accumulator)
    accumulator entry).1
  have retained := Add.Native.Runtime.addInto_preserves_read (environment := environment)
    spec modulus curveA (Add.Native.classifierRead accumulator)
    (Add.Native.classifierRead accumulator) accumulator entry.1 entry.2 actualModulus
    (Add.Native.classifierRead modulus) (accumulator_not_modulus accumulator modulus)
  have doubledModulus : (doubled.1.read (Add.Native.classifierRead modulus)).toNat =
      spec.modulus := (congrArg CShape.Value.toNat retained).trans actualModulus
  exact (arm_preserves_read spec modulus curveA point accumulator _ doubled doubledModulus
    observed separate).trans
    (Add.Native.Runtime.addInto_preserves_read spec modulus curveA _ _ accumulator
      entry.1 entry.2 actualModulus observed separate)

/-- The actual finite fold preserves the modulus guard and each complete caller operand. -/
lemma scalarFoldStep_preserves_read (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = spec.modulus)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : accumulator.key ∉ observed.storageKeys) :
    (scalarFoldStep (environment := environment) spec modulus curveA bits point accumulator
      entry).1.1.read observed = entry.1.read observed := by
  have invariant := Circuit.forRangeRecord_invariant scalarWidth
    (scalarSlot modulus curveA bits point accumulator)
    (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator)
    (fun _ current =>
      (current.1.read (Add.Native.classifierRead modulus)).toNat = spec.modulus ∧
        current.1.read observed = entry.1.read observed)
    (fun index current established => ⟨
      (congrArg CShape.Value.toNat
        (scalarSlotStep_preserves_read spec modulus curveA bits point accumulator index current
          established.1 (Add.Native.classifierRead modulus)
          (accumulator_not_modulus accumulator modulus))).trans established.1,
      (scalarSlotStep_preserves_read spec modulus curveA bits point accumulator index current
        established.1 observed separate).trans established.2⟩)
    entry ⟨actualModulus, rfl⟩
  exact invariant.2

/-- Initialization and every scalar slot preserve all reads outside the actual accumulator. -/
lemma scalarStep_preserves_read (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = spec.modulus)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : accumulator.key ∉ observed.storageKeys) :
    (scalarStep (environment := environment) spec modulus curveA bits point accumulator
      entry).1.1.read observed = entry.1.read observed := by
  let initialized := ((Add.Native.infinityStep (environment := environment) accumulator
    entry.1).1, entry.2)
  have initialModulus : (initialized.1.read (Add.Native.classifierRead modulus)).toNat =
      spec.modulus :=
    (congrArg CShape.Value.toNat (Add.Native.infinityInto_preserves_read accumulator entry.1
      (Add.Native.classifierRead modulus) (accumulator_not_modulus accumulator modulus))).trans
      actualModulus
  exact (scalarFoldStep_preserves_read spec modulus curveA bits point accumulator initialized
    initialModulus observed separate).trans
    (Add.Native.infinityInto_preserves_read accumulator entry.1 observed separate)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
