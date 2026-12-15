/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling.Values
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Execution
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Chronology
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Values

/-!
# Raw finite values of the actual stored-p/a doubling body

The real a-copy reads its actual incoming Store. The chronological Store
bridge therefore makes no free a-preservation premise. Only the private
closed-value helper uses fresh-prefix separation; the Allocation owner
supplies that separation from the real cells and caller transport. Moduli
may be composite, operands and a remain raw finite words, and no curve/group
law or quantum doubling arm is introduced.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Raw finite prefix values retain the original a-word rather than a curve-specification loader. -/
def doublingValues (spec : ModulusSpec width) (a x y : CShape.Word width) :
    Add.Native.DoublingValues width :=
  let xSquared := CShape.wordOfNat width (x.toNat * x.toNat % spec.modulus)
  let doubled := CShape.wordOfNat width ((xSquared.toNat + xSquared.toNat) % spec.modulus)
  let tripled := CShape.wordOfNat width ((doubled.toNat + xSquared.toNat) % spec.modulus)
  let numerator := CShape.wordOfNat width ((tripled.toNat + a.toNat) % spec.modulus)
  let denominator := CShape.wordOfNat width ((y.toNat + y.toNat) % spec.modulus)
  ⟨xSquared, doubled, tripled, a, numerator, denominator⟩

/-- Every exact pure update reads its real predecessor Store, including the a-copy at index3. -/
def doublingStageStore (spec : ModulusSpec width)
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Fin 7 → Store ctx → Store ctx :=
  ![fun store => store.write scratch.xSquared (CShape.wordOfNat width
      ((store.read pointX).toNat * (store.read pointX).toNat % spec.modulus)),
    fun store => store.write scratch.doubledXSquared (CShape.wordOfNat width
      (((store.read (classifierRead scratch.xSquared)).toNat +
        (store.read (classifierRead scratch.xSquared)).toNat) % spec.modulus)),
    fun store => store.write scratch.tripledXSquared (CShape.wordOfNat width
      (((store.read (classifierRead scratch.doubledXSquared)).toNat +
        (store.read (classifierRead scratch.xSquared)).toNat) % spec.modulus)),
    fun store => store.write scratch.a (store.read curveA),
    fun store => store.write scratch.numerator (CShape.wordOfNat width
      (((store.read (classifierRead scratch.tripledXSquared)).toNat +
        (store.read (classifierRead scratch.a)).toNat) % spec.modulus)),
    fun store => store.write scratch.denominator (CShape.wordOfNat width
      (((store.read pointY).toNat + (store.read pointY).toNat) % spec.modulus)),
    fun store => store.write output (Add.Native.affineOutputValue spec
      (store.read pointX) (store.read pointX) (store.read pointY)
      (store.read (classifierRead scratch.numerator))
      (store.read (classifierRead scratch.denominator)))]

/-- The complete pure chronology retains the actual Store read at every one of seven children. -/
def doublingBodyStore (spec : ModulusSpec width)
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (store : Store ctx) : Store ctx :=
  (List.ofFn (doublingStageStore spec curveA pointX pointY scratch output)).foldl
    (fun current update => update current) store

private lemma write_word_preserves_p (store : Store ctx)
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

private lemma write_point_preserves_p (store : Store ctx)
    (output : CWriteRef ctx (PointShape width)) (value : CShape.Value (PointShape width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    (store.write output value).read (classifierRead modulus) =
      store.read (classifierRead modulus) := by
  apply Store.read_write_other
  intro same
  have shapes := CStorageRef.storageRef_shape_eq_of_key
    output.toCStorageRef modulus.toCStorageRef same
  cases shapes

/-- Typed key uniqueness preserves p at all six word writes and the final point write. -/
lemma doublingStageStore_modulus (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7) (store : Store ctx) :
    (doublingStageStore spec curveA pointX pointY scratch output index store).read
      (classifierRead modulus) = store.read (classifierRead modulus) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_p _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_p _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_p _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_p _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_p _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_word_preserves_p _ _ _ _
  refine Fin.cases ?_ (fun index => ?_) index
  · exact write_point_preserves_p _ _ _ _
  exact Fin.elim0 index

section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Initial stored-p agreement gives the exact sole update of each actual child on its input. -/
lemma doublingStageRecord_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7) (before : Store ctx × model.HiddenState)
    (represents : (before.1.read (classifierRead modulus)).toNat = spec.modulus) :
    (doublingStageRecord (environment := environment) spec modulus curveA pointX pointY scratch
      output index before).1.1 =
        doublingStageStore spec curveA pointX pointY scratch output index before.1 := by
  rcases before with ⟨store, hidden⟩
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStageRecord, doublingStageStore]
    exact Field.Native.Shared.runtimeMultiplyStep_store (model := model) spec pointX pointX
      (classifierRead modulus) scratch.xSquared store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStageRecord, doublingStageStore]
    exact Field.Native.Shared.runtimeAddStep_store (model := model) (environment := environment)
      spec (classifierRead scratch.xSquared) (classifierRead scratch.xSquared)
      (classifierRead modulus) scratch.doubledXSquared store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStageRecord, doublingStageStore]
    exact Field.Native.Shared.runtimeAddStep_store (model := model) (environment := environment)
      spec (classifierRead scratch.doubledXSquared) (classifierRead scratch.xSquared)
      (classifierRead modulus) scratch.tripledXSquared store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · rfl
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStageRecord, doublingStageStore]
    exact Field.Native.Shared.runtimeAddStep_store (model := model) (environment := environment)
      spec (classifierRead scratch.tripledXSquared) (classifierRead scratch.a)
      (classifierRead modulus) scratch.numerator store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStageRecord, doublingStageStore]
    exact Field.Native.Shared.runtimeAddStep_store (model := model) (environment := environment)
      spec pointY pointY (classifierRead modulus) scratch.denominator store represents
  refine Fin.cases ?_ (fun index => ?_) index
  · dsimp only [doublingStageRecord, doublingStageStore]
    exact affineIntoStep_store (model := model) (environment := environment) spec modulus
      pointX pointX pointY (classifierRead scratch.numerator)
      (classifierRead scratch.denominator) output store hidden represents
  exact Fin.elim0 index

/-- Every later p guard is derived from the preceding actual returned Store. -/
lemma doublingBodyStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (doublingBodyStep (environment := environment) spec modulus curveA pointX pointY scratch output
      (store, hidden)).1.1 = doublingBodyStore spec curveA pointX pointY scratch output store := by
  apply guarded_record_store (model := model) 7
    (doublingStage (model := model) modulus curveA pointX pointY scratch output)
    (doublingStageRecord (environment := environment) spec modulus curveA pointX pointY scratch
      output)
    (doublingStageStore spec curveA pointX pointY scratch output)
    (fun current => (current.read (classifierRead modulus)).toNat = spec.modulus)
  · intro index entry guard
    exact doublingStageRecord_store (model := model) (environment := environment) spec modulus
      curveA pointX pointY scratch output index entry guard
  · intro index current guard
    rw [doublingStageStore_modulus spec modulus curveA pointX pointY scratch output index current]
    exact guard
  · exact represents

end

/-- The actual seven-call body writes exactly the original finite prefix and nominal result. -/
private lemma doublingBodyStore_values (spec : ModulusSpec width)
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (separate : scratch.Separation pointX pointY)
    (curveAFree : ∀ key ∈ scratch.keys, key ∉ curveA.storageKeys) (store : Store ctx) :
    doublingBodyStore spec curveA pointX pointY scratch output store =
      (doublingArithmeticStore scratch
        (doublingValues spec (store.read curveA) (store.read pointX) (store.read pointY))
        store).write output (affineOutputValue spec (store.read pointX) (store.read pointX)
          (store.read pointY)
          (doublingValues spec (store.read curveA) (store.read pointX)
            (store.read pointY)).numerator
          (doublingValues spec (store.read curveA) (store.read pointX)
            (store.read pointY)).denominator) := by
  have h10 : scratch.doubledXSquared.key ≠ scratch.xSquared.key :=
    Add.Native.doubling_key_ne scratch separate.distinct 1 0 (by decide)
  have h32 : scratch.a.key ≠ scratch.tripledXSquared.key :=
    Add.Native.doubling_key_ne scratch separate.distinct 3 2 (by decide)
  have h54 : scratch.denominator.key ≠ scratch.numerator.key :=
    Add.Native.doubling_key_ne scratch separate.distinct 5 4 (by decide)
  have pointX0 := separate.pointX scratch.xSquared.key (by simp [DoublingScratch.keys])
  have pointX1 := separate.pointX scratch.doubledXSquared.key (by simp [DoublingScratch.keys])
  have pointX2 := separate.pointX scratch.tripledXSquared.key (by simp [DoublingScratch.keys])
  have pointX3 := separate.pointX scratch.a.key (by simp [DoublingScratch.keys])
  have pointX4 := separate.pointX scratch.numerator.key (by simp [DoublingScratch.keys])
  have pointX5 := separate.pointX scratch.denominator.key (by simp [DoublingScratch.keys])
  have pointY0 := separate.pointY scratch.xSquared.key (by simp [DoublingScratch.keys])
  have pointY1 := separate.pointY scratch.doubledXSquared.key (by simp [DoublingScratch.keys])
  have pointY2 := separate.pointY scratch.tripledXSquared.key (by simp [DoublingScratch.keys])
  have pointY3 := separate.pointY scratch.a.key (by simp [DoublingScratch.keys])
  have pointY4 := separate.pointY scratch.numerator.key (by simp [DoublingScratch.keys])
  have pointY5 := separate.pointY scratch.denominator.key (by simp [DoublingScratch.keys])
  have curveA0 := curveAFree scratch.xSquared.key (by simp [DoublingScratch.keys])
  have curveA1 := curveAFree scratch.doubledXSquared.key (by simp [DoublingScratch.keys])
  have curveA2 := curveAFree scratch.tripledXSquared.key (by simp [DoublingScratch.keys])
  let values := doublingValues spec (store.read curveA) (store.read pointX) (store.read pointY)
  let s0 := store
  let s1 := s0.write scratch.xSquared values.xSquared
  let s2 := s1.write scratch.doubledXSquared values.doubledXSquared
  let s3 := s2.write scratch.tripledXSquared values.tripledXSquared
  let s4 := s3.write scratch.a values.a
  let s5 := s4.write scratch.numerator values.numerator
  let s6 := s5.write scratch.denominator values.denominator
  let s7 := s6.write output (affineOutputValue spec (store.read pointX) (store.read pointX)
    (store.read pointY) values.numerator values.denominator)
  have step0 : doublingStageStore spec curveA pointX pointY scratch output 0 s0 = s1 := by
    rfl
  have step1 : doublingStageStore spec curveA pointX pointY scratch output 1 s1 = s2 := by
    change s1.write scratch.doubledXSquared (CShape.wordOfNat width
      (((s1.read (classifierRead scratch.xSquared)).toNat +
        (s1.read (classifierRead scratch.xSquared)).toNat) % spec.modulus)) = s2
    dsimp only [s0, s1, s2]
    simp only [
      classifierRead,
      Store.read_write_same]
    rfl
  have step2 : doublingStageStore spec curveA pointX pointY scratch output 2 s2 = s3 := by
    change s2.write scratch.tripledXSquared (CShape.wordOfNat width
      (((s2.read (classifierRead scratch.doubledXSquared)).toNat +
        (s2.read (classifierRead scratch.xSquared)).toNat) % spec.modulus)) = s3
    dsimp only [s0, s1, s2, s3]
    simp only [
      classifierRead,
      Store.read_write_same,
      Store.read_write_other _ scratch.doubledXSquared scratch.xSquared.toCStorageRef _ h10]
    rfl
  have step3 : doublingStageStore spec curveA pointX pointY scratch output 3 s3 = s4 := by
    change s3.write scratch.a (s3.read curveA) = s4
    dsimp only [s0, s1, s2, s3, s4]
    simp only [
      Store.read_write_of_not_mem_storageKeys _ scratch.tripledXSquared _ curveA curveA2,
      Store.read_write_of_not_mem_storageKeys _ scratch.doubledXSquared _ curveA curveA1,
      Store.read_write_of_not_mem_storageKeys _ scratch.xSquared _ curveA curveA0]
    rfl
  have step4 : doublingStageStore spec curveA pointX pointY scratch output 4 s4 = s5 := by
    change s4.write scratch.numerator (CShape.wordOfNat width
      (((s4.read (classifierRead scratch.tripledXSquared)).toNat +
        (s4.read (classifierRead scratch.a)).toNat) % spec.modulus)) = s5
    dsimp only [s0, s1, s2, s3, s4, s5]
    simp only [
      classifierRead,
      Store.read_write_same,
      Store.read_write_other _ scratch.a scratch.tripledXSquared.toCStorageRef _ h32]
    rfl
  have step5 : doublingStageStore spec curveA pointX pointY scratch output 5 s5 = s6 := by
    change s5.write scratch.denominator (CShape.wordOfNat width
      (((s5.read pointY).toNat + (s5.read pointY).toNat) % spec.modulus)) = s6
    dsimp only [s0, s1, s2, s3, s4, s5, s6]
    simp only [
      Store.read_write_of_not_mem_storageKeys _ scratch.numerator _ pointY pointY4,
      Store.read_write_of_not_mem_storageKeys _ scratch.a _ pointY pointY3,
      Store.read_write_of_not_mem_storageKeys _ scratch.tripledXSquared _ pointY pointY2,
      Store.read_write_of_not_mem_storageKeys _ scratch.doubledXSquared _ pointY pointY1,
      Store.read_write_of_not_mem_storageKeys _ scratch.xSquared _ pointY pointY0]
    rfl
  have step6 : doublingStageStore spec curveA pointX pointY scratch output 6 s6 = s7 := by
    change s6.write output (affineOutputValue spec (s6.read pointX) (s6.read pointX)
      (s6.read pointY) (s6.read (classifierRead scratch.numerator))
        (s6.read (classifierRead scratch.denominator))) = s7
    dsimp only [s0, s1, s2, s3, s4, s5, s6, s7]
    simp only [
      classifierRead,
      Store.read_write_same,
      Store.read_write_of_not_mem_storageKeys _ scratch.denominator _ pointX pointX5,
      Store.read_write_of_not_mem_storageKeys _ scratch.numerator _ pointX pointX4,
      Store.read_write_of_not_mem_storageKeys _ scratch.a _ pointX pointX3,
      Store.read_write_of_not_mem_storageKeys _ scratch.tripledXSquared _ pointX pointX2,
      Store.read_write_of_not_mem_storageKeys _ scratch.doubledXSquared _ pointX pointX1,
      Store.read_write_of_not_mem_storageKeys _ scratch.xSquared _ pointX pointX0,
      Store.read_write_of_not_mem_storageKeys _ scratch.denominator _ pointY pointY5,
      Store.read_write_of_not_mem_storageKeys _ scratch.numerator _ pointY pointY4,
      Store.read_write_of_not_mem_storageKeys _ scratch.a _ pointY pointY3,
      Store.read_write_of_not_mem_storageKeys _ scratch.tripledXSquared _ pointY pointY2,
      Store.read_write_of_not_mem_storageKeys _ scratch.doubledXSquared _ pointY pointY1,
      Store.read_write_of_not_mem_storageKeys _ scratch.xSquared _ pointY pointY0,
      Store.read_write_other _ scratch.denominator scratch.numerator.toCStorageRef _ h54]
  change (doublingStageStore spec curveA pointX pointY scratch output 6
    (doublingStageStore spec curveA pointX pointY scratch output 5
    (doublingStageStore spec curveA pointX pointY scratch output 4
    (doublingStageStore spec curveA pointX pointY scratch output 3
    (doublingStageStore spec curveA pointX pointY scratch output 2
    (doublingStageStore spec curveA pointX pointY scratch output 1
    (doublingStageStore spec curveA pointX pointY scratch output 0
    store))))))) = _
  rw [step0, step1, step2, step3, step4, step5, step6]
  rfl

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
