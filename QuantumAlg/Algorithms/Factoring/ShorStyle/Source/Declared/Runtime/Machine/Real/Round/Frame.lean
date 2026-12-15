/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Separation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Frame
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store

/-!
# The complete retained caller read survives recovery

The actual scope preserves all older keys other than its declared result.
The deterministic record has the original paths and full Reference state.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- All genuine scratch writes and the single lifted output avoid a disjoint caller read. -/
lemma placed_read_other {ctx inner : RuntimeCtx .quantum} {width : Nat} {shape : CShape}
    (cells : Cells inner (fields width)) (transport : Transport ctx inner)
    (separated : cells.TransportSeparated transport)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (other : CInputRef ctx shape) (outputFree : output.key ∉ other.storageKeys)
    (before : Store inner) :
    (CapacityRecovery.step (model := CapacityQuery.model width)
      (refs cells transport modulus parameter phase output) before).1.read
        (transport.liftInput other) = before.read (transport.liftInput other) := by
  let localRefs := refs cells transport modulus parameter phase output
  apply CapacityRecovery.step_read_other (model := CapacityQuery.model width) localRefs
  intro written member
  simp only [CapacityRecovery.writtenKeys, localRefs, refs, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same |
    same | same | same | same | same | same | same
  · exact same ▸ separate_caller cells transport separated 0 other
  · exact same ▸ separate_caller cells transport separated 1 other
  · exact same ▸ separate_caller cells transport separated 2 other
  · exact same ▸ separate_caller cells transport separated 3 other
  · exact same ▸ separate_caller cells transport separated 4 other
  · exact same ▸ separate_caller cells transport separated 5 other
  · exact same ▸ separate_caller cells transport separated 6 other
  · exact same ▸ separate_caller cells transport separated 7 other
  · exact same ▸ separate_caller cells transport separated 8 other
  · exact same ▸ separate_caller cells transport separated 9 other
  · exact same ▸ separate_caller cells transport separated 10 other
  · exact same ▸ separate_caller cells transport separated 11 other
  · exact same ▸ separate_caller cells transport separated 12 other
  · exact same ▸ separate_caller cells transport separated 13 other
  · rw [same, transport.liftWrite_key, transport.liftInput_storageKeys]
    exact outputFree

/-- The actual workspace may update the result while preserving any disjoint caller read. -/
lemma recover_read_other {ctx : RuntimeCtx .quantum} {width : Nat} {shape : CShape}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (environment : (CapacityQuery.model width).Environment)
    (other : CInputRef ctx shape) (outputFree : output.key ∉ other.storageKeys) :
    ∃ record : Store ctx → Store ctx × (recover modulus parameter phase output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)),
        (recover modulus parameter phase output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))) ∧
      ∀ before, (record before).1.read other = before.read other := by
  let post := fun (before after : Store ctx) => after.read other = before.read other
  apply withCells_actualStoreRecord_post (model := CapacityQuery.model width) environment ctx
    (fields width) (recoverBody modulus parameter phase output) post
  intro inner cells _ transport separated
  let localRefs := refs cells transport modulus parameter phase output
  let localStep := CapacityRecovery.step (model := CapacityQuery.model width) localRefs
  refine ⟨localStep, CapacityRecovery.code_execute localRefs environment, ?_⟩
  intro source before reads
  let result := (localStep before).1
  have released : transport.ReadsAs (transport.restrict result) result :=
    transport.workspaceTransport_restrict_readsAs result
  refine ⟨transport.restrict result, ?_, released⟩
  exact (released other).symm.trans
    ((placed_read_other cells transport separated modulus parameter phase output other
      outputFree before).trans
      (reads other))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
