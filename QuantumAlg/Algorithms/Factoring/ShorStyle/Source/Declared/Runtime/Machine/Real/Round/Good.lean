/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Separation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store

/-!
# The actual scoped recovery writes a factor on counted good observations

The original modulus, sampled parameter and actual phase word travel
through the fourteen-cell layout via the usual structural transport. The
selected paid result returns to the same caller output cell.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {ctx : RuntimeCtx .quantum} {N width : Nat}

/-- Readiness is stated on the actual retained source operands and paid phase word. -/
def GoodRecoveryInput (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width))) (store : Store ctx) : Prop :=
  (store.read modulus).toNat = N ∧
    (store.read parameter).second.first.toBool = false ∧
    ∃ (unit : (ZMod N)ˣ) (outcome : Fin (2 * width) → Bool),
      unit ∈ declared.goodEventUnits ∧
      (store.read parameter).first.toNat = Probability.sampledBase unit ∧
      store.read phase = .bits outcome ∧
      OrderFinding.ShorSourceJoint.NativeRecoverableOutcome unit (orderOf unit) outcome

/-- Actual scoped recovery has one full record, successful on every supported good input. -/
lemma recover_good_record (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (odd : ¬ Even N) (bounds : RegisterBounds N width)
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
      ∀ before, (GoodRecoveryInput declared modulus parameter phase before →
        ∃ divisor, (record before).1.read (.storage output.toCStorageRef) =
          .optionSome (CShape.wordOfNat width divisor) ∧
          (divisor = declared.leftFactor ∨ divisor = declared.rightFactor)) ∧
      (∀ {shape : CShape} (other : CInputRef ctx shape),
        output.key ∉ other.storageKeys → (record before).1.read other = before.read other) := by
  let environment := CapacityQuery.environment bounds
  let post := fun (before after : Store ctx) =>
    (GoodRecoveryInput declared modulus parameter phase before →
      ∃ divisor, after.read (.storage output.toCStorageRef) =
        .optionSome (CShape.wordOfNat width divisor) ∧
        (divisor = declared.leftFactor ∨ divisor = declared.rightFactor)) ∧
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
  intro admission
  obtain ⟨legal, noEarly, unit, outcome, good, storedBase, measured, recoverable⟩ := admission
  have modulusValue : (before.read localRefs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (reads modulus)).trans legal
  have baseValue : (before.read localRefs.parameter).first.toNat = Probability.sampledBase unit :=
    (congrArg (fun value => value.first.toNat) (reads parameter)).trans storedBase
  have earlyValue : (before.read localRefs.parameter).second.first.toBool = false :=
    (congrArg (fun value => value.second.first.toBool) (reads parameter)).trans noEarly
  have phaseValue : before.read localRefs.phase = .bits outcome := (reads phase).trans measured
  have candidateFree : localRefs.candidate.key ∉
      (CInputRef.product (CapacityRecovery.read localRefs.adjacent)
        localRefs.modulus).storageKeys :=
    by
      intro present
      rcases List.mem_append.mp present with fromAdjacent | fromModulus
      · exact separate_local cells distinct 7 6 (by decide) fromAdjacent
      · exact separate_caller cells transport separated 7 modulus fromModulus
  obtain ⟨divisor, written, correct⟩ := CapacityRecovery.code_good_odd
    (model := CapacityQuery.model width) localRefs declared odd bounds unit good outcome before
    modulusValue baseValue earlyValue phaseValue recoverable
    (actual_odd_frame cells transport modulus parameter phase output distinct separated)
    (actual_guard_separated cells transport modulus parameter phase output distinct)
    (actual_power_frame cells transport modulus parameter phase output distinct separated)
    (actual_selection_frame cells transport modulus parameter phase output distinct separated)
    (actual_verifier_separated cells transport modulus parameter phase output distinct separated)
    (separate_local cells distinct 4 0 (by decide)) candidateFree
    (separate_local cells distinct 12 7 (by decide))
    (separate_local cells distinct 13 10 (by decide))
  have outputRead := released (.storage output.toCStorageRef)
  rw [transport.liftWrite_input] at outputRead
  exact ⟨divisor, outputRead.symm.trans written, correct⟩

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
