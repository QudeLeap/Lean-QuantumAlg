/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Even
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Sound
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Frame

/-!
# Sound returned factors from the actual scoped caller recovery

Every supported present payload names a declared factor of the caller's
modulus. An even legal input produces two on this same paid recovery path.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual scoped output is sound and the even arm always returns two. -/
lemma recover_sound_record {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (bounds : RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    ∃ record : Store ctx → Store ctx × (recover modulus parameter phase output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)),
        (recover modulus parameter phase output).execute (CapacityQuery.environment bounds)
          Reference state = state.mapClassical (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))) ∧
      ∀ before, ((before.read modulus).toNat = N →
        let result := (record before).1.read (FirstAccepted.cellRead output)
        (∀ factor : Fin (2 ^ width), result = .optionSome (.unsignedWord factor) →
          factor.val = declared.leftFactor ∨ factor.val = declared.rightFactor) ∧
        (Even N → result = .optionSome (CShape.wordOfNat width 2))) ∧
      (∀ {shape : CShape} (other : CInputRef ctx shape),
        output.key ∉ other.storageKeys → (record before).1.read other = before.read other) := by
  let environment := CapacityQuery.environment bounds
  let post := fun (before after : Store ctx) =>
    ((before.read modulus).toNat = N →
      let result := after.read (FirstAccepted.cellRead output)
      (∀ factor : Fin (2 ^ width), result = .optionSome (.unsignedWord factor) →
        factor.val = declared.leftFactor ∨ factor.val = declared.rightFactor) ∧
      (Even N → result = .optionSome (CShape.wordOfNat width 2))) ∧
    (∀ {shape : CShape} (other : CInputRef ctx shape),
      output.key ∉ other.storageKeys → after.read other = before.read other)
  apply withCells_actualStoreRecord_post (model := CapacityQuery.model width) environment ctx
    (fields width) (recoverBody modulus parameter phase output) post
  intro inner cells distinct transport separated
  let localRefs := refs cells transport modulus parameter phase output
  let localStep := CapacityRecovery.step (model := CapacityQuery.model width) localRefs
  refine ⟨localStep, CapacityRecovery.code_execute localRefs environment, ?_⟩
  intro source before reads
  let result := (localStep before).1
  have released : transport.ReadsAs (transport.restrict result) result :=
    transport.workspaceTransport_restrict_readsAs result
  refine ⟨transport.restrict result, ⟨?_, ?_⟩, released⟩
  swap
  · intro shape other free
    exact (released other).symm.trans
      ((placed_read_other cells transport separated modulus parameter phase output other
        free before).trans (reads other))
  intro legal
  have represented : (before.read localRefs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (reads modulus)).trans legal
  have outputRead := released (.storage output.toCStorageRef)
  rw [transport.liftWrite_input] at outputRead
  have verify := actual_verifier_separated cells transport modulus parameter phase output
    distinct separated
  have divisionCandidate := separate_local cells distinct 12 7 (by decide)
  have resultAccepted := separate_local cells distinct 13 10 (by decide)
  constructor
  · intro factor present
    exact CapacityRecovery.step_sound (model := CapacityQuery.model width) localRefs declared
      bounds.register_fits before represented
      (actual_odd_frame cells transport modulus parameter phase output distinct separated)
      (actual_power_frame cells transport modulus parameter phase output distinct separated)
      (actual_selection_frame cells transport modulus parameter phase output distinct separated)
      verify divisionCandidate resultAccepted factor (outputRead.trans present)
  · intro even
    exact outputRead.symm.trans
      (CapacityRecovery.code_even_result (model := CapacityQuery.model width) localRefs
        declared even bounds.register_fits before represented
        (separate_caller cells transport separated 8 modulus)
        (separate_caller cells transport separated 9 modulus)
        (separate_local cells distinct 9 8 (by decide))
        (separate_caller cells transport separated 7 modulus)
        (separate_local cells distinct 7 9 (by decide))
        (separate_local cells distinct 7 8 (by decide))
        verify divisionCandidate resultAccepted)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
