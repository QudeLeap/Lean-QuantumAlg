/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Execution
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Born
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Store
import all QuantumAlg.Core.Execution.Store.Ext
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read
import all QuantumAlg.Core.Execution.Basis.Seeded

/-!
# The original short-DLP amplitude after actual paid observation preparation

A supported borrowed modulus and sampled parameter determine the original
full operator on the same bank. No live caller cell changes during this
scoped stage, so its original Born formula holds on each entire Store fiber.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N)) (input : Input N)

private abbrev Bank := Native.context base noQuantum N
private abbrev liveParameter := Native.liftInput base noQuantum N parameter
private abbrev liveModulus := Native.liftInput base noQuantum N modulus

/-- A legal modulus and the original sampler support admit each physical input block. -/
def sampleAdmitted (store : Store (Bank base noQuantum N)) : Prop :=
  validInputs (liveModulus base noQuantum N modulus) (liveParameter base noQuantum N parameter)
    input store

private lemma sampleStage_store_matrix {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1)
    (original : Store (Bank base noQuantum N)) :
    (((sampleStage base noQuantum N modulus parameter).execute (sourceEnvironment input)
      Reference state).filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
            (original.read (liveParameter base noQuantum N parameter))).matrix
            (sourceEnvironment input).quantum)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix := by
  obtain ⟨record, law, kept⟩ := scopedStage_storeUnitaryRecord (bankWires base noQuantum N)
    (liveModulus base noQuantum N modulus) (liveParameter base noQuantum N parameter)
    input (sourceEnvironment input)
  have same (store) : (record store).1 = store := by
    apply Store.store_eq_of_storage_reads
    intro _ ref
    have readback := kept store store (Transport.workspaceTransport_readsAs_id store)
      (.storage ref)
    simpa only [Transport.liftInput_id] using readback
  have recordEq : record = fun store => (store, (record store).2) :=
    funext fun store => Prod.ext (same store) rfl
  exact Circuit.unitaryRecord_store_matrix (sampleStage base noQuantum N modulus parameter)
    (oldStageOperator (bankWires base noQuantum N)
      (liveParameter base noQuantum N parameter) (sourceEnvironment input))
    (fun store => (record store).2) (sourceEnvironment input) state
    (recordEq ▸ law Reference state supported) original

/-- The same actual paid stage gives the original evolved vector on every supported input fiber. -/
lemma sampleStage_seed_entry {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1)
    (seeded : BasisSeeded.Holds (Bank base noQuantum N).quantumLayout.zeroLabel state)
    (original : Store (Bank base noQuantum N))
    (left right : (Bank base noQuantum N).register.Index) (leftRef rightRef : Reference.Index) :
    (((sampleStage base noQuantum N modulus parameter).execute (sourceEnvironment input)
      Reference state).filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      (ShortDLP.BornProbability.evolvedState (Native.encoding input)
        (parameterUnit (original.read (liveParameter base noQuantum N parameter)))
        (parameterTarget (original.read (liveParameter base noQuantum N parameter)))).normalized
          (Native.basisEquiv N (Native.nativeOracle_context_wires base noQuantum N) left) *
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          ((Bank base noQuantum N).quantumLayout.zeroLabel, leftRef)
          ((Bank base noQuantum N).quantumLayout.zeroLabel, rightRef) *
        star ((ShortDLP.BornProbability.evolvedState (Native.encoding input)
          (parameterUnit (original.read (liveParameter base noQuantum N parameter)))
          (parameterTarget (original.read (liveParameter base noQuantum N parameter)))).normalized
            (Native.basisEquiv N (Native.nativeOracle_context_wires base noQuantum N) right)) := by
  rw [sampleStage_store_matrix base noQuantum N modulus parameter input state supported original]
  refine (BasisSeeded.unitary_entry (Bank base noQuantum N).quantumLayout.zeroLabel state seeded
    ((Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
      (original.read (liveParameter base noQuantum N parameter))).matrix
      (sourceEnvironment input).quantum)
    original left right leftRef rightRef).trans ?_
  rw [declared_member_zero_amplitude, declared_member_zero_amplitude]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
