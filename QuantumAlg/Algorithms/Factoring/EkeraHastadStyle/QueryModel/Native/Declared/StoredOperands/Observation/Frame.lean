/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Reuse
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Frame
import all QuantumAlg.Core.Execution.Reference.Weighted

/-!
# Complete reference frame through the paid short-DLP observation

The actual scoped record keeps the caller Store and acts locally on its bank.
An observation separated from the original readout and pack destinations
therefore retains its full weight through the same complete circuit.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N)) (input : Input N)

private abbrev Bank := Native.context base noQuantum N

/-- The actual scoped stage preserves every Store-weighted reference entry. -/
lemma sampleStage_weighted_reference {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1)
    (weight : Store (Bank base noQuantum N) → ℂ)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((sampleStage base noQuantum N modulus parameter).execute (sourceEnvironment input)
        Reference state) (fun entry _ => weight entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) leftRef rightRef := by
  let wires := bankWires base noQuantum N
  let liveParameter := Native.liftInput base noQuantum N parameter
  let liveModulus := Native.liftInput base noQuantum N modulus
  let environment := sourceEnvironment input
  obtain ⟨record, law, kept⟩ :=
    scopedStage_storeUnitaryRecord wires liveModulus liveParameter input environment
  have same (store) : (record store).1 = store := by
    apply Store.store_eq_of_storage_reads
    intro _ ref
    have readback := kept store store (Transport.workspaceTransport_readsAs_id store)
      (.storage ref)
    simpa only [Transport.liftInput_id] using readback
  let operator := oldStageOperator wires liveParameter environment
  have actual := law Reference state supported
  change Circuit.ExecutesStoreUnitaryRecord (sampleStage base noQuantum N modulus parameter)
    record operator environment Reference state at actual
  rw [actual, ExecutionState.referenceFiberSum_mapClassical]
  simp only [same]
  exact ExecutionState.referenceFiberSum_applyLocalUnitary state
    (fun entry => operator entry.1) (fun entry => weight entry.1) leftRef rightRef

/-- The real measured sample preserves all weights unchanged by the two terminal writes. -/
lemma sampleBody_weighted_reference {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1)
    (weight : Store (Bank base noQuantum N) → ℂ)
    (stable : ∀ store basis, weight ((measuredStore base noQuantum N store basis).applyOp
      (packing base noQuantum N)) = weight store)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((sampleBody base noQuantum N modulus parameter).execute (sourceEnvironment input)
        Reference state) (fun entry _ => weight entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) leftRef rightRef := by
  refine (sampleBody_reference base noQuantum N modulus parameter
    (environment := sourceEnvironment input) state weight leftRef rightRef).trans ?_
  simp only [stable]
  exact sampleStage_weighted_reference base noQuantum N modulus parameter input state supported
    weight leftRef rightRef

/-- Terminal measurement and packing preserve admission throughout the actual sample. -/
lemma sampleBody_admitted {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1)
    (stable : ∀ store basis,
      sampleAdmitted base noQuantum N modulus parameter input
        ((measuredStore base noQuantum N store basis).applyOp (packing base noQuantum N)) ↔
          sampleAdmitted base noQuantum N modulus parameter input store) :
    ∀ record, 0 < (((sampleBody base noQuantum N modulus parameter).execute
      (sourceEnvironment input) Reference state).block record).mass →
      sampleAdmitted base noQuantum N modulus parameter input record.1 := by
  classical
  let domain := sampleAdmitted base noQuantum N modulus parameter input
  let next := (sampleBody base noQuantum N modulus parameter).execute
    (sourceEnvironment input) Reference state
  refine ExecutionState.supported_of_reference_zero next (fun entry => domain entry.1) ?_
  intro leftRef rightRef
  have stableWeight (store basis) :
      (if domain ((measuredStore base noQuantum N store basis).applyOp (packing base noQuantum N))
        then (0 : ℂ) else 1) = if domain store then 0 else 1 := by
    simp only [domain, stable]
  exact (sampleBody_weighted_reference base noQuantum N modulus parameter input state supported
    (fun store => if domain store then 0 else 1) stableWeight leftRef rightRef).trans
    (ExecutionState.referenceFiberSum_bad_eq_zero state (fun entry => domain entry.1)
      supported leftRef rightRef)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
