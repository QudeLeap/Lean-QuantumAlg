/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Store
import all QuantumAlg.Components.Classical.ConstantWord.Store
import all QuantumAlg.Core.Execution.Basis.Seeded.Admission
import all QuantumAlg.Core.Execution.Basis.Seeded.Record
import all QuantumAlg.Core.Execution.Random.Observation
import all QuantumAlg.Core.Execution.Random.Probability
import all QuantumAlg.Core.Execution.Reference.Support

/-!
# Original paid RSA source with an actual borrowed modulus read

The original random draw, ordered proposal scan, GCD decision and parameter
packing retain their widths and paths. One native resize supplies their
shared modulus cell from the actual caller input.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.Source

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShorStyle.Canonical.Sampler
open scoped BigOperators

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
  Proposal.scan (model := Model) (Layout.underRead sample (modulusBits N))
    (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))

private abbrev decideParameter :=
  Decision.circuit (model := Model) (Layout.shared ctx (modulusBits N))
    (Layout.scratch ctx (modulusBits N)) (Layout.gcdResultCell ctx (modulusBits N))
    (Layout.underWrite output (modulusBits N))

/-- Only the literal old modulus loader is replaced in the paid sampler body. -/
def body : Circuit Model (SamplerCtx (ctx := ctx) N) (SamplerCtx (ctx := ctx) N) :=
  ((BitWord.instruction (execution := Model) (loadOp N modulus)).seq
    (borrowedScan N sample)).seq (decideParameter N output)

private def bodyStep (store : Store (SamplerCtx (ctx := ctx) N)) :
    Store (SamplerCtx (ctx := ctx) N) × (body N modulus sample output).Path :=
  let loaded := BitWord.instructionStep (execution := Model) (loadOp N modulus) store
  let selected := Proposal.foldSteps (model := Model) (Layout.underRead sample (modulusBits N))
    (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
    (List.ofFn (fun proposal : Fin residueProposalCount => proposal)) loaded.1
  let parameter := Decision.step (model := Model) (Layout.shared ctx (modulusBits N))
    (Layout.scratch ctx (modulusBits N)) (Layout.gcdResultCell ctx (modulusBits N))
    (Layout.underWrite output (modulusBits N)) selected.1
  (parameter.1, ((loaded.2, selected.2), parameter.2))

/-- The real source parameter is packed into the original caller destination. -/
abbrev parameter : Circuit Model ctx ctx :=
  ShorStyle.Canonical.Sampler.Program.scopes (model := Model) ctx (modulusBits N)
    (body N modulus sample output)

private def scopedStep (width : Nat)
    (inner : Circuit Model (Layout.context ctx width) (Layout.context ctx width))
    (step : Store (Layout.context ctx width) → Store (Layout.context ctx width) × inner.Path)
    (store : Store ctx) :
    Store ctx ×
      (ShorStyle.Canonical.Sampler.Program.scopes (model := Model) ctx width inner).Path :=
  let next := step (Layout.pushStore width store)
  (Layout.popStore width next.1, next.2)

/-- Complete actual caller Store and native sampler path. -/
abbrev parameterStep (store : Store ctx) : Store ctx × (parameter N modulus sample output).Path :=
  scopedStep (modulusBits N) (body N modulus sample output)
    (bodyStep N modulus sample output) store

private lemma body_execute (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (SamplerCtx (ctx := ctx) N) Reference (Model.HiddenState × History)) :
    (body N modulus sample output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := bodyStep N modulus sample output entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  simp only [body, borrowedScan, Proposal.scan, decideParameter, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute, Proposal.proposalFold_execute, Decision.decision_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma scoped_execute (width : Nat)
    (inner : Circuit Model (Layout.context ctx width) (Layout.context ctx width))
    (step : Store (Layout.context ctx width) → Store (Layout.context ctx width) × inner.Path)
    (environment : Model.Environment)
    (innerLaw : ∀ (reference : Register) {History : Type} [Fintype History]
      (state : State (Layout.context ctx width) reference (Model.HiddenState × History)),
      inner.execute environment reference state = state.mapClassical (fun entry =>
        let next := step entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History)) :
    (ShorStyle.Canonical.Sampler.Program.scopes (model := Model) ctx width inner).execute
      environment Reference state = state.mapClassical (fun entry =>
        let next := scopedStep width inner step entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  exact (ShorStyle.Canonical.Sampler.Program.samplerScopes_execute
    (model := Model) (environment := environment) width inner step
    (fun reference _ _ state =>
      (innerLaw reference state).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
    Reference state).trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The existing lexical source scopes retain the whole Reference and original History. -/
lemma parameter_execute (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (Model.HiddenState × History)) :
    (parameter N modulus sample output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := parameterStep N modulus sample output entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) :=
  scoped_execute (modulusBits N) (body N modulus sample output)
    (bodyStep N modulus sample output) environment
    (body_execute N modulus sample output environment) Reference state

/-- On the original sampled bits the paid adapter writes precisely the original parameter. -/
lemma parameter_store (input : Input N) (store : Store ctx)
    (readModulus : (store.read modulus).toNat = N) (drawn : Fin (2 ^ residueSamplingBits N))
    (sampled : store.read sample = .bits (PackedSample.storedBits drawn)) :
    (parameterStep N modulus sample output store).1 =
      store.write output (parameterValue input drawn) := by
  let backing := Layout.pushStore (modulusBits N) store
  have live : (backing.read (Layout.underRead modulus (modulusBits N))).toNat = N :=
    (congrArg CShape.Value.toNat (Layout.samplerLayout_push_read modulus (modulusBits N)
      store)).trans readModulus
  have loader : backing.applyOp (loadOp N modulus) =
      (Scan.loaderStep (model := Model) N backing).1 := by
    unfold Scan.loaderStep
    rw [ConstantWord.constantWord_fold_store]
    exact congrArg (fun value => backing.write (Layout.modulusCell ctx (modulusBits N))
      (CShape.wordOfNat (modulusBits N + 1) value)) live
  have same : (parameterStep N modulus sample output store).1 =
      (ShorStyle.Canonical.Sampler.Program.step (model := Model) N sample output store).1 := by
    simp only [parameterStep, scopedStep, bodyStep, ShorStyle.Canonical.Sampler.Program.step,
      ShorStyle.Canonical.Sampler.Program.innerStep, Scan.step, BitWord.instructionStep]
    exact congrArg (fun initialized =>
      Layout.popStore (modulusBits N) (Decision.step (model := Model)
        (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
        (Layout.gcdResultCell ctx (modulusBits N)) (Layout.underWrite output (modulusBits N))
        (Proposal.foldSteps (model := Model) (Layout.underRead sample (modulusBits N))
          (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
          (List.ofFn (fun slot : Fin residueProposalCount => slot)) initialized).1).1) loader
  exact same.trans (ShorStyle.Canonical.Sampler.Program.samplerProgram_store (model := Model)
    input.samplerInput sample output store drawn sampled)

/-- One native draw precedes the actual stored-modulus source preparation. -/
def draw (destination : CWriteRef ctx (.bits (residueSamplingBits N))) : Circuit Model ctx ctx :=
  (PackedSample.draw (model := Model) N destination).seq
    (parameter N modulus (FirstAccepted.cellRead destination) output)

private abbrev DrawHistory (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (History : Type) := Store ctx × (Model.HiddenState ×
      (History × (draw N modulus output destination).Path))

private def drawStep {Path Next : Type} (step : Store ctx → Store ctx × Path)
    (record : Path → Next) (sampled : Store ctx) : Store ctx × Next :=
  let next := step sampled
  (next.1, record next.2)

private lemma drawStep_store {Path Next : Type} (step : Store ctx → Store ctx × Path)
    (record : Path → Next) (sampled : Store ctx) :
    (drawStep step record sampled).1 = (step sampled).1 := rfl

private def drawRecord (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    {History : Type}
    (entry : (Store ctx × (Model.HiddenState × History)) × Fin (2 ^ residueSamplingBits N)) :
    DrawHistory N modulus output destination History :=
  let sampled := entry.1.1.write destination (.bits (PackedSample.storedBits entry.2))
  drawStep (parameterStep N modulus (FirstAccepted.cellRead destination) output)
    (fun path => (entry.1.2.1, (entry.1.2.2, (
      (PackedSample.drawPathEquiv (model := Model) N destination).symm entry.2, path)))) sampled

/-- Exactly one uniform original sample is used by the actual scoped source. -/
lemma draw_execute (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (Model.HiddenState × History)) :
    (draw N modulus output destination).execute environment Reference state =
      @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
        (Execution.uniformChoice state ⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩)
        (drawRecord N modulus output destination) := by
  unfold draw
  rw [Circuit.execute_seq, PackedSample.packedSample_draw_execute, parameter_execute]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Each actual source draw stores its original complete parameter for the next batch stage. -/
lemma draw_parameter_store (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N))) (store : Store ctx)
    (readModulus : (store.read modulus).toNat = N)
    (free : destination.key ∉ modulus.storageKeys) (choice : Fin (2 ^ residueSamplingBits N)) :
    let sampled := store.write destination (.bits (PackedSample.storedBits choice))
    (parameterStep N modulus (FirstAccepted.cellRead destination) output sampled).1 =
      sampled.write output (parameterValue input choice) := by
  intro sampled
  have actual := Store.read_write_of_not_mem_storageKeys store destination
    (.bits (PackedSample.storedBits choice)) modulus free
  exact parameter_store N modulus (FirstAccepted.cellRead destination) output input sampled
    ((congrArg CShape.Value.toNat actual).trans readModulus) choice
    (Store.read_write_same store destination (.bits (PackedSample.storedBits choice)))

private lemma supported_uniform_input {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (count : ℕ+) (update : C × Fin count → D) (result : D)
    (active : 0 < ((@ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
      (Execution.uniformChoice state count) update).block result).mass) :
    ∃ entry, update entry = result ∧ 0 < (state.block entry.1).mass := by
  obtain ⟨entry, recorded, supported⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ (Classical.decEq _) _
      (Execution.uniformChoice state count) update result).mp active
  refine ⟨entry, recorded, ?_⟩
  have actualMass := Execution.uniformChoice_block_mass state count entry.1 entry.2
  by_contra absent
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (count : ℝ)⁻¹ by positivity) (le_of_not_gt absent))) (actualMass ▸ supported)

private def ChoiceReads (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N))) (store : Store ctx) : Prop :=
  (store.read modulus).toNat = N ∧
    ∃ choice : Fin (2 ^ residueSamplingBits N),
      store.read (FirstAccepted.cellRead destination) = .bits (PackedSample.storedBits choice) ∧
      store.read (FirstAccepted.cellRead output) = parameterValue input choice

private lemma draw_record_reads (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (store : Store ctx) (readModulus : (store.read modulus).toNat = N)
    (choice : Fin (2 ^ residueSamplingBits N)) :
    let sampled := store.write destination (.bits (PackedSample.storedBits choice))
    ChoiceReads N modulus output input destination
      (parameterStep N modulus (FirstAccepted.cellRead destination) output sampled).1 := by
  intro sampled
  have record := draw_parameter_store N modulus output input destination store readModulus
    drawFree choice
  rw [record]
  have separate : output.key ≠ destination.key := by
    intro same
    have impossible := CStorageRef.storageRef_shape_eq_of_key output.toCStorageRef
      destination.toCStorageRef same
    cases impossible
  exact ⟨(congrArg CShape.Value.toNat
      ((Store.read_write_of_not_mem_storageKeys sampled output _ modulus outFree).trans
        (Store.read_write_of_not_mem_storageKeys store destination _ modulus drawFree))).trans
      readModulus,
    ⟨choice, (Store.read_write_other sampled output destination.toCStorageRef _
      separate).trans (Store.read_write_same store destination _),
      Store.read_write_same sampled output _⟩⟩

private lemma uniform_map_positive {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (count : ℕ+) (update : C × Fin count → D)
    (actual : ExecutionState D R)
    (equation : actual = @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
      (Execution.uniformChoice state count) update)
    (condition : D → Prop)
    (preserved : ∀ entry, 0 < (state.block entry.1).mass → condition (update entry)) :
    ∀ result, 0 < (actual.block result).mass → condition result := by
  intro result active
  have mapped := equation ▸ active
  obtain ⟨entry, recorded, supported⟩ := supported_uniform_input state count update result mapped
  exact recorded ▸ preserved entry supported

private abbrev drawCount := (⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩ : ℕ+)

private lemma draw_record_store
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    {History : Type} (entry : (Store ctx × (Model.HiddenState × History)) × Fin (drawCount N)) :
    (drawRecord N modulus output destination entry).1 =
      (parameterStep N modulus (FirstAccepted.cellRead destination) output
        (entry.1.1.write destination (.bits (PackedSample.storedBits entry.2)))).1 := by
  unfold drawRecord
  exact drawStep_store _ _ _

private lemma draw_update_reads (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    {History : Type} (entry : (Store ctx × (Model.HiddenState × History)) × Fin (drawCount N))
    (admitted : (entry.1.1.read modulus).toNat = N) :
    ChoiceReads N modulus output input destination
      (drawRecord N modulus output destination entry).1 := by
  rw [draw_record_store]
  exact draw_record_reads N modulus output input destination drawFree outFree
    entry.1.1 admitted entry.2

/-- Every positive source record keeps the bits and parameter of the same actual finite draw. -/
lemma draw_supported_choice (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (result : DrawHistory N modulus output destination History)
    (positive : 0 < (((draw N modulus output destination).execute
      environment Reference state).block result).mass) :
    ChoiceReads N modulus output input destination result.1 := by
  let actual := (draw N modulus output destination).execute environment Reference state
  let condition (saved : DrawHistory N modulus output destination History) :=
    ChoiceReads N modulus output input destination saved.1
  let update : (Store ctx × (Model.HiddenState × History)) × Fin (drawCount N) →
      DrawHistory N modulus output destination History :=
    drawRecord N modulus output destination
  have kept (entry : (Store ctx × (Model.HiddenState × History)) × Fin (drawCount N))
      (active : 0 < (state.block entry.1).mass) : condition (update entry) :=
    draw_update_reads N modulus output input destination drawFree outFree entry
      (admitted entry.1 active)
  have executed := draw_execute N modulus output destination environment Reference state
  exact uniform_map_positive state (drawCount N) update actual executed condition kept result
    positive

/-- Positive source results supply the actual modulus and the original prepared parameter. -/
lemma draw_supported (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let drawn := (draw N modulus output destination).execute environment Reference state
    ∀ result, 0 < (drawn.block result).mass →
      (result.1.read modulus).toNat = N ∧
        ∃ choice : Fin (2 ^ residueSamplingBits N),
          result.1.read (FirstAccepted.cellRead output) = parameterValue input choice := by
  intro drawn result active
  obtain ⟨kept, choice, _, value⟩ := draw_supported_choice N modulus output input destination
    drawFree outFree environment Reference state admitted result active
  exact ⟨kept, choice, value⟩

/-- Read the original finite draw from its own retained physical bit cell. -/
def chosenSample (destination : CInputRef ctx (.bits (residueSamplingBits N)))
    (stored : Store ctx) : Fin (2 ^ residueSamplingBits N) :=
  BitWord.Random.sampleEquiv (residueSamplingBits N) (stored.read destination)

/-- The actual packed parameter agrees with the draw decoded from the same retained record. -/
def DrawAgreement (input : Input N)
    (destination : CInputRef ctx (.bits (residueSamplingBits N)))
    (parameter : CInputRef ctx (ParameterShape N)) (stored : Store ctx) : Prop :=
  stored.read parameter = parameterValue input (chosenSample N destination stored)

/-- The agreement on the original actual sample is preserved in every positive source record. -/
lemma draw_supported_agreement (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let drawn := (draw N modulus output destination).execute environment Reference state
    ∀ result, 0 < (drawn.block result).mass →
      (result.1.read modulus).toNat = N ∧
        DrawAgreement N input (FirstAccepted.cellRead destination) (FirstAccepted.cellRead output)
          result.1 := by
  intro drawn result active
  obtain ⟨kept, choice, saved, value⟩ := draw_supported_choice N modulus output input destination
    drawFree outFree environment Reference state admitted result active
  refine ⟨kept, ?_⟩
  have same : chosenSample N (FirstAccepted.cellRead destination) result.1 = choice := by
    unfold chosenSample
    rw [saved, ← PackedSample.decoded_sample]
    exact Equiv.apply_symm_apply _ _
  exact value.trans (congrArg (parameterValue input) same.symm)

/-- The original uniform source and packed parameter write act on the complete caller Store. -/
def sourceKernel (input : Input N) (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (weight : Store ctx → ℂ) (stored : Store ctx) : ℂ :=
  ∑ choice : Fin (2 ^ residueSamplingBits N),
    (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
      weight ((stored.write destination (.bits (PackedSample.storedBits choice))).write
        output (parameterValue input choice))

/-- The real prepared source transports each reference coefficient by its original draw. -/
lemma draw_reference_kernel (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Store ctx → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((draw N modulus output destination).execute environment Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => sourceKernel N output input destination weight entry.1) left right := by
  rw [draw_execute]
  refine (ExecutionState.referenceFiberSum_mapClassical (decision := Classical.decEq _) _
    (drawRecord N modulus output destination) _ left right).trans ?_
  let count : ℕ+ := ⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩
  refine (Execution.referenceFiberSum_uniformChoice state count
    (fun entry _ => weight (drawRecord N modulus output destination entry).1) left right).trans ?_
  apply ExecutionState.referenceFiberSum_congr_on_positive state _ _
  intro entry active _
  unfold sourceKernel
  apply Finset.sum_congr rfl
  intro choice _
  have original := draw_record_store N modulus output destination (History := History)
    (entry, choice)
  have prepared := draw_parameter_store N modulus output input destination
    entry.1 (admitted entry active) drawFree choice
  have recorded := original.trans prepared
  refine (congrArg (fun saved => (((count : ℝ)⁻¹ : ℝ) : ℂ) * weight saved) recorded).trans ?_
  rw [Complex.ofReal_inv]
  rfl

private lemma mapped_uniform_seeded (count : ℕ+) (seed : ctx.register.Index)
    {Reference : Register} {History Result : Type} [Fintype History] [Fintype Result]
    (state : State ctx Reference History) (seeded : BasisSeeded.Holds seed state)
    (update : (Store ctx × History) × Fin count → Store ctx × Result) :
    BasisSeeded.Holds seed (@ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
      (Execution.uniformChoice state count) update) := by
  apply BasisSeeded.of_block_marginal_support seed
  intro entry basis outside
  rw [DensityOperator.marginalLeft_matrix]
  apply Finset.sum_eq_zero
  intro reference _
  let chosen := Execution.uniformChoice state count
  have matrix := @ExecutionState.mapClassical_block_matrix _ _ _ _ (Classical.decEq _) _
    chosen update entry
  rw [matrix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro original _
  split_ifs
  · have empty := BasisSeeded.block_diagonal_zero seed state seeded original.1
      basis outside reference
    rw [Execution.uniformChoice_block_matrix state count original.1 original.2,
      Matrix.smul_apply, empty, smul_zero]
  · rfl

/-- The actual draw and paid classical source keep an already established physical seed. -/
lemma draw_seeded (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (environment : Model.Environment) (seed : ctx.register.Index)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds seed state) :
    BasisSeeded.Holds seed
      ((draw N modulus output destination).execute environment Reference state) := by
  rw [draw_execute]
  exact mapped_uniform_seeded ⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩ seed state seeded
    (drawRecord N modulus output destination)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.Source
