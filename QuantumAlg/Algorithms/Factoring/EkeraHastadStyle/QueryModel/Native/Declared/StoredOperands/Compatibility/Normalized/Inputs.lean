/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Query
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalize.Execution
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation

/-! # Actual original modulus and canonical generator with all caller inputs preserved -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

variable {ctx : RuntimeCtx .quantum} {N : Nat}
  (cells : Cells ctx (normalizationShapes N)) (parameter : CInputRef ctx (ParameterShape N))

/-- The real literal modulus load on the scoped register. -/
def modulusLoad : Circuit (model N) ctx ctx :=
  ConstantWord.circuit (model := model N) (modulusCell cells) N

/-- The genuine constant-word path. -/
def modulusLoadRecord (store : Store ctx) : Store ctx × (modulusLoad cells).Path :=
  ConstantWord.foldStep (model := model N) (modulusCell cells)
    (List.ofFn (ConstantWord.constantBits (arithmeticBits N + 1) N)) store

/-- The real division and narrowing on the lifted caller's generator. -/
def generatorReduction : Circuit (model N) ctx ctx :=
  normalizeGenerator (model := model N) (.first parameter)
    (modulusInput cells) (divisionCell cells) (generatorCell cells)

/-- The genuine path through both paid arithmetic operations. -/
def generatorReductionRecord (store : Store ctx) :
    Store ctx × (generatorReduction cells parameter).Path :=
  normalizeGeneratorRecord (model := model N) (.first parameter)
    (modulusInput cells) (divisionCell cells) (generatorCell cells) store

/-- The paid modulus load has identity action on every joint quantum-reference block. -/
lemma modulusLoad_storeUnitaryRecord (environment : (model N).Environment) :
    Circuit.HasStoreUnitaryRecordOn (fun _ => True) (modulusLoad cells)
      (modulusLoadRecord cells) (fun _ => 1) environment := by
  apply Circuit.HasStoreUnitaryRecordOn.of_classical
  intro Reference History historyFinite state
  exact ConstantWord.constantWord_fold_execute (model := model N) (modulusCell cells)
    _ Reference state

/-- The exact modulus fits the explicitly widened destination word. -/
lemma modulusLoad_exact (store : Store ctx) :
    ((modulusLoadRecord cells store).1.read (modulusInput cells)).toNat = N := by
  have fits : N < 2 ^ arithmeticBits N :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide : 1 < (2 : Nat)) (N + 1))
  have wider : 2 ^ arithmeticBits N ≤ 2 ^ (arithmeticBits N + 1) := by
    rw [pow_succ]
    omega
  exact (ConstantWord.constantWord_read (model := model N) (modulusCell cells) N store).trans
    (Nat.mod_eq_of_lt (fits.trans_le wider))

/-- The arithmetic suffix preserves every other input, and reads the literal modulus. -/
lemma generatorReduction_keeps (store : Store ctx) {shape : CShape}
    (observer : CInputRef ctx shape)
    (divisionFree : (divisionCell cells).key ∉ observer.storageKeys)
    (generatorFree : (generatorCell cells).key ∉ observer.storageKeys) :
    ((generatorReductionRecord cells parameter store).1.read observer) = store.read observer :=
  normalizedGenerator_keeps_read (.first parameter) (modulusInput cells)
    (divisionCell cells) (generatorCell cells) store observer divisionFree generatorFree

/-- The normalized parameter goes to the original query with the actual canonical first word. -/
lemma generatorReduction_canonical (input : Input N) (distinct : cells.Distinct)
    (store : Store ctx) (known : (store.read (modulusInput cells)).toNat = N) :
    canonicalInputs (modulusInput cells) (normalizedInput cells parameter)
      (generatorReductionRecord cells parameter store).1 ∧
    ((generatorReductionRecord cells parameter store).1.read
      (normalizedInput cells parameter)).first.toNat =
      (store.read parameter).first.toNat % N := by
  have keys := workspaceCells_cellAt_key_injective cells distinct
  have divisionFree : (divisionCell cells).key ∉ (modulusInput cells).storageKeys := by
    intro member
    have same : (divisionCell cells).key = (modulusCell cells).key :=
      List.mem_singleton.mp member
    have equal : (1 : Fin (normalizationShapes N).length) = 0 := keys same
    have value := congrArg Fin.val equal
    change 1 = 0 at value
    omega
  have generatorFree : (generatorCell cells).key ∉ (modulusInput cells).storageKeys := by
    intro member
    have same : (generatorCell cells).key = (modulusCell cells).key :=
      List.mem_singleton.mp member
    have equal : (2 : Fin (normalizationShapes N).length) = 0 := keys same
    have value := congrArg Fin.val equal
    change 2 = 0 at value
    omega
  have wide := Nat.le_pow_clog (by decide : 1 < (2 : Nat)) N
  have positive : 0 < (store.read (modulusInput cells)).toNat := by
    rw [known]
    exact Nat.zero_lt_of_lt input.modulus_gt_one
  have fits : (store.read (modulusInput cells)).toNat ≤ 2 ^ modulusBits N :=
    known.trans_le wide
  have reduced := normalizedGenerator_read (.first parameter) (modulusInput cells)
    (divisionCell cells) (generatorCell cells) store positive fits
  rw [known] at reduced
  have moduloBound : (store.read parameter).first.toNat % N < N :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt input.modulus_gt_one)
  refine ⟨⟨?_, ?_⟩, reduced⟩
  · exact (congrArg CShape.Value.toNat (generatorReduction_keeps cells parameter store
      (modulusInput cells) divisionFree generatorFree)).trans known
  · exact reduced.trans_lt moduloBound

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
