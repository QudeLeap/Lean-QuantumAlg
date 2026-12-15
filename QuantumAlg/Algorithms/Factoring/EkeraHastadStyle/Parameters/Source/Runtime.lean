/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Store
import all QuantumAlg.Components.Classical.ConstantWord.Store

/-!
# Original paid RSA source with an actual borrowed modulus read

The original random draw, ordered proposal scan, GCD decision and parameter
packing retain their widths and paths. One native resize supplies their
shared modulus cell from the actual caller input.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

open Execution ClassicalRoutines
open ShorStyle.Canonical.Sampler
open scoped BigOperators

variable (oracle : OracleModel)

local notation "SamplerModel" => StoredTarget.targetModel oracle

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (sample : CInputRef ctx (.bits (residueSamplingBits N)))
  (output : CWriteRef ctx (ParameterShape N))

private abbrev SamplerCtx := Layout.context ctx (modulusBits N)

/-- The paid loader reads the original modulus through the actual eleven lexical cells. -/
def loadOp :
    ClassicalOp (.unsignedWord (arithmeticBits N + 1)) (.unsignedWord (modulusBits N + 1))
      (SamplerCtx (ctx := ctx) N) (SamplerCtx (ctx := ctx) N) :=
  .wordResize (arithmeticBits N + 1) (modulusBits N + 1) _
    (Layout.underRead modulus (modulusBits N)) (Layout.modulusCell ctx (modulusBits N))

private abbrev borrowedScan :=
  Proposal.scan (model := SamplerModel) (Layout.underRead sample (modulusBits N))
    (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))

private abbrev decideParameter :=
  Decision.circuit (model := SamplerModel) (Layout.shared ctx (modulusBits N))
    (Layout.scratch ctx (modulusBits N)) (Layout.gcdResultCell ctx (modulusBits N))
    (Layout.underWrite output (modulusBits N))

/-- Only the literal old modulus loader is replaced in the paid sampler body. -/
def body : Circuit SamplerModel (SamplerCtx (ctx := ctx) N) (SamplerCtx (ctx := ctx) N) :=
  ((BitWord.instruction (execution := SamplerModel) (loadOp N modulus)).seq
    (borrowedScan oracle N sample)).seq (decideParameter oracle N output)

private def bodyStep (store : Store (SamplerCtx (ctx := ctx) N)) :
    Store (SamplerCtx (ctx := ctx) N) × (body oracle N modulus sample output).Path :=
  let loaded := BitWord.instructionStep (execution := SamplerModel) (loadOp N modulus) store
  let selected := Proposal.foldSteps (model := SamplerModel)
    (Layout.underRead sample (modulusBits N))
    (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
    (List.ofFn (fun proposal : Fin residueProposalCount => proposal)) loaded.1
  let parameter := Decision.step (model := SamplerModel) (Layout.shared ctx (modulusBits N))
    (Layout.scratch ctx (modulusBits N)) (Layout.gcdResultCell ctx (modulusBits N))
    (Layout.underWrite output (modulusBits N)) selected.1
  (parameter.1, ((loaded.2, selected.2), parameter.2))

/-- The real source parameter is packed into the original caller destination. -/
abbrev parameter : Circuit SamplerModel ctx ctx :=
  ShorStyle.Canonical.Sampler.Program.scopes (model := SamplerModel) ctx (modulusBits N)
    (body oracle N modulus sample output)

private def scopedStep (width : Nat)
    (inner : Circuit SamplerModel (Layout.context ctx width) (Layout.context ctx width))
    (step : Store (Layout.context ctx width) → Store (Layout.context ctx width) × inner.Path)
    (store : Store ctx) :
    Store ctx ×
      (ShorStyle.Canonical.Sampler.Program.scopes (model := SamplerModel) ctx width inner).Path :=
  let next := step (Layout.pushStore width store)
  (Layout.popStore width next.1, next.2)

/-- Complete actual caller Store and native sampler path. -/
abbrev parameterStep (store : Store ctx) :
    Store ctx × (parameter oracle N modulus sample output).Path :=
  scopedStep oracle (modulusBits N) (body oracle N modulus sample output)
    (bodyStep oracle N modulus sample output) store

private lemma body_execute (environment : (SamplerModel).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (SamplerCtx (ctx := ctx) N) Reference ((SamplerModel).HiddenState × History)) :
    (body oracle N modulus sample output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := bodyStep oracle N modulus sample output entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  simp only [body, borrowedScan, Proposal.scan, decideParameter, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute, Proposal.proposalFold_execute, Decision.decision_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma scoped_execute (width : Nat)
    (inner : Circuit SamplerModel (Layout.context ctx width) (Layout.context ctx width))
    (step : Store (Layout.context ctx width) → Store (Layout.context ctx width) × inner.Path)
    (environment : (SamplerModel).Environment)
    (innerLaw : ∀ (reference : Register) {History : Type} [Fintype History]
      (state : State (Layout.context ctx width) reference ((SamplerModel).HiddenState × History)),
      inner.execute environment reference state = state.mapClassical (fun entry =>
        let next := step entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((SamplerModel).HiddenState × History)) :
    (ShorStyle.Canonical.Sampler.Program.scopes (model := SamplerModel) ctx width inner).execute
      environment Reference state = state.mapClassical (fun entry =>
        let next := scopedStep oracle width inner step entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  exact (ShorStyle.Canonical.Sampler.Program.samplerScopes_execute
    (model := SamplerModel) (environment := environment) width inner step
    (fun reference _ _ state =>
      (innerLaw reference state).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
    Reference state).trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The existing lexical source scopes retain the whole Reference and original History. -/
lemma parameter_execute (environment : (SamplerModel).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((SamplerModel).HiddenState × History)) :
    (parameter oracle N modulus sample output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := parameterStep oracle N modulus sample output entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) :=
  scoped_execute oracle (modulusBits N) (body oracle N modulus sample output)
    (bodyStep oracle N modulus sample output) environment
    (body_execute oracle N modulus sample output environment) Reference state

/-- On the original sampled bits the paid adapter writes precisely the original parameter. -/
lemma parameter_store (input : Input N) (store : Store ctx)
    (readModulus : (store.read modulus).toNat = N) (drawn : Fin (2 ^ residueSamplingBits N))
    (sampled : store.read sample = .bits (PackedSample.storedBits drawn)) :
    (parameterStep oracle N modulus sample output store).1 =
      store.write output (parameterValue input drawn) := by
  let backing := Layout.pushStore (modulusBits N) store
  have live : (backing.read (Layout.underRead modulus (modulusBits N))).toNat = N :=
    (congrArg CShape.Value.toNat (Layout.samplerLayout_push_read modulus (modulusBits N)
      store)).trans readModulus
  have loader : backing.applyOp (loadOp N modulus) =
      (Scan.loaderStep (model := SamplerModel) N backing).1 := by
    unfold Scan.loaderStep
    rw [ConstantWord.constantWord_fold_store]
    exact congrArg (fun value => backing.write (Layout.modulusCell ctx (modulusBits N))
      (CShape.wordOfNat (modulusBits N + 1) value)) live
  have same : (parameterStep oracle N modulus sample output store).1 =
      (ShorStyle.Canonical.Sampler.Program.step (model := SamplerModel)
        N sample output store).1 := by
    simp only [parameterStep, scopedStep, bodyStep, ShorStyle.Canonical.Sampler.Program.step,
      ShorStyle.Canonical.Sampler.Program.innerStep, Scan.step, BitWord.instructionStep]
    exact congrArg (fun initialized =>
      Layout.popStore (modulusBits N) (Decision.step (model := SamplerModel)
        (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
        (Layout.gcdResultCell ctx (modulusBits N)) (Layout.underWrite output (modulusBits N))
        (Proposal.foldSteps (model := SamplerModel) (Layout.underRead sample (modulusBits N))
          (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
          (List.ofFn (fun slot : Fin residueProposalCount => slot)) initialized).1).1) loader
  exact same.trans (ShorStyle.Canonical.Sampler.Program.samplerProgram_store (model := SamplerModel)
    input.samplerInput sample output store drawn sampled)

/-- One native draw precedes the actual stored-modulus source preparation. -/
def draw (destination : CWriteRef ctx (.bits (residueSamplingBits N))) :
    Circuit SamplerModel ctx ctx :=
  (PackedSample.draw (model := SamplerModel) N destination).seq
    (parameter oracle N modulus (.storage destination.toCStorageRef) output)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource
