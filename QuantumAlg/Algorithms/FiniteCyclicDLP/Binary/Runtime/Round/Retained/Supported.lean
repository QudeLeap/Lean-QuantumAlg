/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Retained
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support

/-! # The supported real preparation and round preserve any untouched retained word -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))
    (environment : (geometry.model G).Environment)

private lemma record_supported_read
    {shape : CShape} (read : CInputRef ctx shape) (accept : shape.Value → Prop)
    (path : Store ctx → prepare.Path)
    (operator : Store ctx → UnitaryOperator ctx.register)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (record : Circuit.ExecutesStoreUnitaryRecord prepare (fun store => (store, path store))
      operator environment Reference state)
    (prior : ∀ row, 0 < (state.block row).mass → accept (row.1.read read)) :
    ∀ row, 0 < ((prepare.execute environment Reference state).block row).mass →
      accept (row.1.read read) := by
  intro row live
  unfold Circuit.ExecutesStoreUnitaryRecord at record
  rw [record] at live
  obtain ⟨original, represented, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ row).mp live
  rw [ExecutionState.applyUnitary_block_mass] at supported
  exact (congrArg Prod.fst represented) ▸ prior original supported

/-- Every positive full record sees the untouched word in the same admitted pre-round fiber. -/
lemma round_supported_keepsRead
    {shape : CShape} (read : CInputRef ctx shape) (accept : shape.Value → Prop)
    (path : Store ctx → prepare.Path)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (elsewhere : ∀ item ∈ readouts, item.output.key ∉ read.storageKeys)
    (resetAside : scratch.key ∉ read.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (record : Circuit.ExecutesStoreUnitaryRecord prepare (fun store => (store, path store))
      operator environment Reference state)
    (prior : ∀ row, 0 < (state.block row).mass → accept (row.1.read read)) :
    ∀ row, 0 < (((roundWithPreparation prepare same qubits readouts scratch).execute
      environment Reference state).block row).mass →
      accept (row.1.read read) := by
  let query := queryCode (G := G) same
  let header := prepare.seq query
  let inverse := fourierCode (G := G) same
  let observe := observeCode (G := G) (geometry := geometry) readouts
  let clear := clearCode (G := G) (geometry := geometry) qubits scratch
  let tail := inverse.seq (observe.seq clear)
  have prepared := record_supported_read prepare environment read accept path operator
    state record prior
  have queryKept : KeepsRead query environment read accept := KeepsRead.unitary _ _ _ _
  have inverseKept : KeepsRead inverse environment read accept := KeepsRead.unitary _ _ _ _
  have observed : KeepsRead observe environment read accept := by
    apply KeepsRead.of_filter
    intro Ref H finite state value
    exact readoutSequence_retained_read environment readouts read elsewhere value Ref state
  have reset : KeepsRead clear environment read accept := by
    intro Ref H finite state live
    exact roundReset_preserves_read qubits scratch environment read resetAside accept Ref
      state live
  have tailKeeps := KeepsRead.seq _ _ environment read accept inverseKept
    (KeepsRead.seq _ _ environment read accept observed reset)
  intro entry positive
  obtain ⟨endRow, related, following⟩ :=
    sequentialPrefix_positive header tail environment Reference state entry positive
  have middle : ∀ row, 0 < ((header.execute environment Reference state).block row).mass →
      accept (row.1.read read) := by
    intro row active
    obtain ⟨queried, matched, live⟩ :=
      sequentialPrefix_positive prepare query environment Reference state row active
    exact (congrArg Prod.fst matched) ▸
      queryKept Reference (prepare.execute environment Reference state) prepared queried live
  exact (congrArg Prod.fst related) ▸ tailKeeps Reference
    (header.execute environment Reference state) middle endRow following

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
