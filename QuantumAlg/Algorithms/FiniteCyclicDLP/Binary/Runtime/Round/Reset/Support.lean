/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reset.State

/-! # On positive paths the actual full reset leaves each supported retained read unchanged -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2))

private def resetSupportCode : Circuit (geometry.model G) ctx ctx :=
  ZReset.sequence (resetRealizations geometry qubits) (ZReset.Bank.readouts qubits scratch)
    BitWord.model (ClassicalFiniteGroupOracle.model G)

/-- The actual quantum reset cannot create positive support at a different retained read. -/
lemma roundReset_preserves_read (environment : (geometry.model G).Environment)
    {shape : CShape} (observed : CInputRef ctx shape)
    (apart : scratch.key ∉ observed.storageKeys) (valid : shape.Value → Prop)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (live : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read observed)) :
    let after := (resetSupportCode (G := G) (geometry := geometry) qubits scratch).execute
      environment Reference state
    ∀ entry, 0 < (after.block entry).mass → valid (entry.1.read observed) := by
  intro after entry positive
  by_contra invalid
  let value := entry.1.read observed
  let predicate := fun (store : Store ctx) => store.read observed = value
  have empty : state.filterClassical (fun record => predicate record.1) = ExecutionState.zero := by
    apply ExecutionState.ext
    intro record
    by_cases selected : predicate record.1
    · have observedValue : record.1.read observed = entry.1.read observed := selected
      have unsupported : ¬ 0 < (state.block record).mass := fun supported =>
        invalid (observedValue ▸ live record supported)
      have zero := state.block_eq_zero_of_mass_eq_zero record
        (le_antisymm (le_of_not_gt unsupported) (state.block record).mass_nonneg)
      simp only [ExecutionState.filterClassical_block, selected, ite_true, zero,
        ExecutionState.zero_block]
    · simp only [ExecutionState.filterClassical_block, selected, ite_false,
        ExecutionState.zero_block]
  let fiber := after.filterClassical (fun record => predicate record.1)
  have marginalZero : fiber.quantumMarginal = DensityOperator.zero _ := by
    apply DensityOperator.ext
    funext row col
    rcases row with ⟨left, leftRef⟩
    rcases col with ⟨right, rightRef⟩
    change ((after.filterClassical (fun record => predicate record.1)).quantumMarginal.matrix
      (left, leftRef) (right, rightRef)) = 0
    have exactEntry := roundReset_retained_entry geometry qubits scratch environment observed value
      apart state left right leftRef rightRef
    change (fiber.quantumMarginal.matrix (left, leftRef) (right, rightRef)) = 0
    refine exactEntry.trans ?_
    change (if left = ctx.quantumLayout.zeroLabel ∧ right = ctx.quantumLayout.zeroLabel then
      ∑ basis : ctx.register.Index, (state.filterClassical
        (fun record => predicate record.1)).quantumMarginal.matrix
          (basis, leftRef) (basis, rightRef) else 0) = 0
    rw [empty]
    simp [ExecutionState.quantumMarginal]
  have tooSmall := fiber.block_mass_le entry
  rw [← ExecutionState.quantumMarginal_mass fiber, marginalZero, DensityOperator.zero_mass]
    at tooSmall
  have sameBlock : fiber.block entry = after.block entry := by
    apply ite_eq_left
    rfl
  rw [sameBlock] at tooSmall
  exact (not_lt_of_ge tooSmall) positive

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
