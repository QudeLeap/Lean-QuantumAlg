/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Affine.Values
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Values
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Stored modulus through the actual affine chronology

Every destination has a different shape from the stored modulus. The unique
live-key typing therefore preserves p through every real returned store,
including packing. The actual nine-child record consequently has the original
complete finite-word update. Scratch separation is used only to identify the
closed point value; no later incoming modulus guard is assumed.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment}
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma write_word_preserves_modulus (store : Store ctx)
    (output : CWriteRef ctx (.unsignedWord width)) (value : CShape.Word width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    (store.write output value).read (classifierRead modulus) =
      store.read (classifierRead modulus) := by
  apply Store.read_write_other
  intro same
  have shapes := CStorageRef.storageRef_shape_eq_of_key
    output.toCStorageRef modulus.toCStorageRef same
  have impossible : width = width + 1 := CShape.unsignedWord.inj shapes
  omega

private lemma write_point_preserves_modulus (store : Store ctx)
    (output : CWriteRef ctx (PointShape width)) (value : CShape.Value (PointShape width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    (store.write output value).read (classifierRead modulus) =
      store.read (classifierRead modulus) := by
  apply Store.read_write_other
  intro same
  have shapes := CStorageRef.storageRef_shape_eq_of_key
    output.toCStorageRef modulus.toCStorageRef same
  cases shapes

/-- Unique live-key typing preserves the real p-word through every original destination write. -/
lemma affineStageStore_modulus (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 9) (store : Store ctx) :
    (Add.Native.affineStageStore spec leftX rightX leftY numerator denominator scratch output
      index store).read (classifierRead modulus) = store.read (classifierRead modulus) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_modulus (model := model) _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_point_preserves_modulus (model := model) _ _ _ _
  exact Fin.elim0 index

private lemma guarded_record_store (count : Nat)
    (body : Fin count → Circuit model ctx ctx)
    (records : ∀ index, Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (body index).Path)
    (updates : Fin count → Store ctx → Store ctx) (valid : Store ctx → Prop)
    (step : ∀ index entry, valid entry.1 → (records index entry).1.1 = updates index entry.1)
    (preserved : ∀ index store, valid store → valid (updates index store))
    (entry : Store ctx × model.HiddenState) (initial : valid entry.1) :
    (Circuit.forRangeRecord count body records entry).1.1 =
      (List.ofFn updates).foldl (fun store update => update store) entry.1 := by
  induction count generalizing entry with
  | zero => rfl
  | succ count ih =>
      change (Circuit.forRangeRecord count (fun index => body index.succ)
        (fun index => records index.succ) (records 0 entry).1).1.1 = _
      have next : valid (records 0 entry).1.1 := by
        rw [step 0 entry initial]
        exact preserved 0 entry.1 initial
      rw [ih (fun index => body index.succ) (fun index => records index.succ)
        (fun index => updates index.succ) (fun index => step index.succ)
        (fun index => preserved index.succ) (records 0 entry).1 next,
        List.ofFn_succ, List.foldl_cons, step 0 entry initial]

variable [BitWord.Selected model]

/-- Every later modulus guard follows from the real preceding write, including service updates. -/
lemma affineBodyStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (affineBodyStep (environment := environment) spec modulus leftX rightX leftY numerator
      denominator scratch output (store, hidden)).1.1 =
      Add.Native.affineBodyStore spec leftX rightX leftY numerator denominator scratch output
        store := by
  apply guarded_record_store (model := model) 9
    (affineStage modulus leftX rightX leftY numerator denominator scratch output)
    (affineStageRecord (environment := environment) spec modulus leftX rightX leftY numerator
      denominator scratch output)
    (Add.Native.affineStageStore spec leftX rightX leftY numerator denominator scratch output)
    (fun current => (current.read (classifierRead modulus)).toNat = spec.modulus)
  · intro index entry guard
    exact affineStageRecord_store spec modulus leftX rightX leftY numerator denominator
      scratch output index entry guard
  · intro index current guard
    rw [affineStageStore_modulus (model := model) spec modulus leftX rightX leftY
      numerator denominator scratch output index current]
    exact guard
  · exact represents

/-- The same actual record returns the closed raw finite point and complete caller Store. -/
lemma affineBodyStep_values (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (separate : scratch.Separation leftX rightX leftY numerator denominator)
    (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (affineBodyStep (environment := environment) spec modulus leftX rightX leftY numerator
      denominator scratch output (store, hidden)).1.1 =
      (Add.Native.affineArithmeticStore scratch
        (Add.Native.affineValues spec (store.read leftX) (store.read rightX)
          (store.read leftY) (store.read numerator) (store.read denominator)) store).write output
            ((Add.Native.affineValues spec (store.read leftX) (store.read rightX)
              (store.read leftY) (store.read numerator) (store.read denominator)).point
                (store.read (classifierRead scratch.tag))) := by
  rw [affineBodyStep_store spec modulus leftX rightX leftY numerator denominator scratch output
    store hidden represents]
  exact Add.Native.affineBodyStore_values spec leftX rightX leftY numerator denominator
    scratch output separate store

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
