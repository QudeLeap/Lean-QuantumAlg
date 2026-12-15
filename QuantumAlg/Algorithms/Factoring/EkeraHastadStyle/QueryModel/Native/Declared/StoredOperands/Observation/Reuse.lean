/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Probability
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Reference
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Selected.Law
import all QuantumAlg.Core.Execution.Reference.Admission

/-!
# Conditioned Born law for actual borrowed-modulus bank reuse

The existing paid reset preserves each complete Store weight. In particular,
it preserves admission of the original two operands and restores the same
physical zero before the scoped paid stage.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N)) (input : Input N)

private abbrev Bank := Native.context base noQuantum N

/-- The actual leased reset preserves admission of the borrowed modulus and sampled parameter. -/
lemma reset_admitted {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1) :
    ∀ record, 0 < (((resetBank base noQuantum N).execute (sourceEnvironment input)
      Reference state).block record).mass →
      sampleAdmitted base noQuantum N modulus parameter input record.1 := by
  classical
  let domain := sampleAdmitted base noQuantum N modulus parameter input
  let reset := (resetBank base noQuantum N).execute (sourceEnvironment input) Reference state
  refine ExecutionState.supported_of_reference_zero reset (fun entry => domain entry.1) ?_
  intro leftRef rightRef
  exact (reset_reference base noQuantum N (environment := sourceEnvironment input) state
    (fun store => if domain store then 0 else 1) leftRef rightRef).trans
      (ExecutionState.referenceFiberSum_bad_eq_zero state (fun entry => domain entry.1)
        supported leftRef rightRef)

/-- The actual reset and native observation have the original weighted short-DLP law. -/
lemma reusedCode_outcome_weighted_reference
    (readWeight : Store (Bank base noQuantum N) → ℂ)
    (readWeight_stable : ∀ store basis,
      readWeight ((measuredStore base noQuantum N store basis).applyOp
        (packing base noQuantum N)) = readWeight store)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      sampleAdmitted base noQuantum N modulus parameter input entry.1)
    (outcome : Fin (measurementBits N) → Bool) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((reusedCode base noQuantum N modulus parameter).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => readWeight entry.1 * (if entry.1.read
        (.storage (Native.resultRef base noQuantum N).toCStorageRef) =
        CShape.Value.bits outcome then 1 else 0)) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => readWeight entry.1 * sourceWeight N input
        (entry.1.read (Native.liftInput base noQuantum N parameter)) outcome)
        leftRef rightRef := by
  let reset := (resetBank base noQuantum N).execute (sourceEnvironment input) Reference state
  let weight := fun store : Store (Bank base noQuantum N) =>
    readWeight store * sourceWeight N input
      (store.read (Native.liftInput base noQuantum N parameter)) outcome
  have first := Circuit.referenceFiberSum_execute_seq (environment := sourceEnvironment input)
    (resetBank base noQuantum N) (sampleBody base noQuantum N modulus parameter) state
    (fun store => readWeight store * (if store.read
      (.storage (Native.resultRef base noQuantum N).toCStorageRef) =
      CShape.Value.bits outcome then 1 else 0)) leftRef rightRef
  have seeded := reset_seeded base noQuantum N (environment := sourceEnvironment input) state
  have admitted := reset_admitted base noQuantum N modulus parameter input state supported
  have born := sampleBody_outcome_weighted_reference base noQuantum N modulus input parameter
    readWeight readWeight_stable reset admitted seeded outcome leftRef rightRef
  have fibers := BasisSeeded.referenceFiberSum_seed _ reset seeded weight leftRef rightRef
  exact first.trans (born.trans (fibers.symm.trans
    (reset_reference base noQuantum N (environment := sourceEnvironment input) state weight
      leftRef rightRef)))

/-- The actual reused observation carries equal post-measurement weights through the reset. -/
lemma reusedCode_reference_congr {environment : (model N).Environment}
    (left right : Store (Bank base noQuantum N) → ℂ)
    (agree : ∀ store basis,
      left ((measuredStore base noQuantum N store basis).applyOp (packing base noQuantum N)) =
      right ((measuredStore base noQuantum N store basis).applyOp (packing base noQuantum N)))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N) Reference ((model N).HiddenState × History))
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((reusedCode base noQuantum N modulus parameter).execute environment Reference state)
      (fun entry _ => left entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum
      ((reusedCode base noQuantum N modulus parameter).execute environment Reference state)
      (fun entry _ => right entry.1) leftRef rightRef := by
  let reset := (resetBank base noQuantum N).execute environment Reference state
  have leftSeq := Circuit.referenceFiberSum_execute_seq (environment := environment)
    (resetBank base noQuantum N) (sampleBody base noQuantum N modulus parameter)
    state left leftRef rightRef
  have rightSeq := Circuit.referenceFiberSum_execute_seq (environment := environment)
    (resetBank base noQuantum N) (sampleBody base noQuantum N modulus parameter)
    state right leftRef rightRef
  exact leftSeq.trans ((sampleBody_reference_congr base noQuantum N modulus parameter
    (environment := environment) left right agree reset leftRef rightRef).trans rightSeq.symm)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
