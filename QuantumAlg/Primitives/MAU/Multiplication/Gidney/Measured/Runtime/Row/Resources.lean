/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Arithmetic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.Modular.NativePower.Multiply.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size

/-!
# Paid row preparation, native quantum resources and complete stored syntax

The basis loader and three modular-product operations are real classical
instructions. They add no quantum event, but their syntax and simultaneous
classical cells remain charged. The same actual Capacity record supplies the
original quantum bounds; zero operators never remove stored syntax arms.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row

noncomputable section

open Execution ClassicalRoutines ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Every compiled loader bit, its composition, and all three multiply operations count. -/
lemma row_preparation_size (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width)) :
    (preparation (oracles := oracles) (services := services)
      selector coefficient modulus weight).size = 4 * width + 9 := by
  rw [preparation, Circuit.circuit_seq_size, ConstantWord.constantWord_size,
    NativePower.Runtime.scopedMultiply_size]
  omega

/-- Both actual modulus arms and every real loader, multiply and workspace node remain stored. -/
lemma row_program_size (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).size ≤
        516 * width + 92 * (width - 1) + 2 * (width - 2) + 159 := by
  have tail := Capacity.capacity_program_size (oracles := oracles) (services := services)
    (ctx := weightCtx ctx width) physical sameWires (frame layout selector)
    (underWeight modulus width) (NativePower.wordRead (weightCell ctx width))
  rw [program, Circuit.circuit_workspace_size, Circuit.circuit_seq_size, row_preparation_size]
  omega

private lemma loader_quantumEvents (weight : CWriteRef ctx (.unsignedWord width))
    (bits : List Bool) : ∀ path : (ConstantWord.fold
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) weight bits).Path,
    Reduction.quantumEvents ((ConstantWord.fold
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bits).eventTrace path) = [] := by
  induction bits with
  | nil => intro path; rfl
  | cons bit bits ih =>
      intro path
      change Reduction.quantumEvents
        ((ConstantWord.append (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bit).eventTrace path.1 ++
          (ConstantWord.fold (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bits).eventTrace path.2) = []
      rw [Reduction.quantumEvents_append, ConstantWord.constantWord_append_eventTrace, ih]
      cases bit <;> simp [Reduction.quantumEvents, ConstantWord.shiftEvent,
        ConstantWord.incrementEvent]

private lemma loader_length (weight : CWriteRef ctx (.unsignedWord width))
    (bits : List Bool) : ∀ path : (ConstantWord.fold
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) weight bits).Path,
    ((ConstantWord.fold (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bits).eventTrace path).length ≤ 2 * bits.length := by
  induction bits with
  | nil => intro path; exact Nat.le_refl 0
  | cons bit bits ih =>
      intro path
      change (((ConstantWord.append
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bit).eventTrace path.1) ++
        (ConstantWord.fold (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bits).eventTrace path.2).length ≤ _
      rw [List.length_append, ConstantWord.constantWord_append_eventTrace]
      have later := ih path.2
      cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append,
        List.length_nil, List.length_cons] <;> omega

private lemma loader_classical (weight : CWriteRef ctx (.unsignedWord width))
    (bits : List Bool) : ∀ path : (ConstantWord.fold
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) weight bits).Path,
    Reduction.classicalOperations ((ConstantWord.fold
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bits).eventTrace path) ≤
      2 * bits.length := by
  induction bits with
  | nil => intro path; exact Nat.le_refl 0
  | cons bit bits ih =>
      intro path
      change Reduction.classicalOperations
        ((ConstantWord.append (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bit).eventTrace path.1 ++
          (ConstantWord.fold (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight bits).eventTrace path.2) ≤ _
      rw [Reduction.classicalOperations_append, ConstantWord.constantWord_append_eventTrace]
      have later := ih path.2
      cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        ConstantWord.shiftEvent, ConstantWord.incrementEvent, List.length_cons,
        Reduction.classicalOperations, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Resource.Event.classicalOperationWeight] at *
      all_goals omega

/-- Paid basis loading and modular multiplication emit no quantum event. -/
lemma row_preparation_quantumEvents (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (path : (preparation (oracles := oracles) (services := services)
      selector coefficient modulus weight).Path) :
    Reduction.quantumEvents
      ((preparation selector coefficient modulus weight).eventTrace path) = [] := by
  rcases path with ⟨loadPath, multiplyPath⟩
  have loaded : Reduction.quantumEvents ((ConstantWord.circuit
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val)).eventTrace loadPath) = [] :=
    loader_quantumEvents weight
      (List.ofFn (ConstantWord.constantBits width (2 ^ selector.val))) loadPath
  change Reduction.quantumEvents
    ((ConstantWord.circuit (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val)).eventTrace loadPath ++
      (NativePower.scopedMultiply
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient (NativePower.wordRead weight)
        modulus weight).eventTrace multiplyPath) = []
  rw [Reduction.quantumEvents_append, NativePower.nativePower_scopedMultiply_eventTrace,
    loaded]
  rfl

/-- Quantum duration is zero only for this real classical preparation, not general durations. -/
lemma row_preparation_quantumDepth (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (path : (preparation (oracles := oracles) (services := services)
      selector coefficient modulus weight).Path) :
    (preparation selector coefficient modulus weight).depth Resource.Event.quantumDuration path =
      0 := by
  have loaded := ConstantWord.constantWord_depth_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) weight (2 ^ selector.val)
    Resource.Event.quantumDuration path.1
  have zero : (ConstantWord.circuit (model := .quantum AlgorithmGate.model oracles BitWord.model
      services) weight (2 ^ selector.val)).depth Resource.Event.quantumDuration path.1 = 0 := by
    simpa only [ConstantWord.shiftEvent, ConstantWord.incrementEvent,
      Resource.Event.quantumDuration, Nat.add_zero, Nat.mul_zero, Nat.le_zero] using loaded
  change (ConstantWord.circuit
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val)).depth
      Resource.Event.quantumDuration path.1 +
    (NativePower.scopedMultiply
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient (NativePower.wordRead weight)
      modulus weight).depth Resource.Event.quantumDuration path.2 = 0
  rw [zero, NativePower.nativePower_scopedMultiply_durationDepth]
  rfl

/-- The real preparation contributes at most two loader operations per bit and three product ops. -/
lemma row_preparation_classical (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (path : (preparation (oracles := oracles) (services := services)
      selector coefficient modulus weight).Path) :
    Reduction.classicalOperations
      ((preparation selector coefficient modulus weight).eventTrace path) ≤ 2 * width + 3 := by
  have loaded := loader_classical weight
    (List.ofFn (ConstantWord.constantBits width (2 ^ selector.val))) path.1
  rw [List.length_ofFn] at loaded
  change Reduction.classicalOperations
    ((ConstantWord.circuit (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val)).eventTrace path.1 ++
      (NativePower.scopedMultiply
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient (NativePower.wordRead weight)
        modulus weight).eventTrace path.2) ≤ _
  rw [Reduction.classicalOperations_append, NativePower.nativePower_scopedMultiply_eventTrace]
  change Reduction.classicalOperations
    ((ConstantWord.circuit (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val)).eventTrace path.1) + 3 ≤ _
  dsimp only [ConstantWord.circuit]
  omega

/-- Every syntactic path retains exactly its actual Capacity child's quantum event sequence. -/
lemma row_quantumEvents (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).Path) :
    Reduction.quantumEvents
      ((program layout selector physical sameWires coefficient modulus).eventTrace path) =
      Reduction.quantumEvents ((Capacity.program (ctx := weightCtx ctx width)
        physical sameWires (frame layout selector) (underWeight modulus width)
        (NativePower.wordRead (weightCell ctx width))).eventTrace path.2) := by
  change Reduction.quantumEvents
    ((preparation selector (underWeight coefficient width) (underWeight modulus width)
      (weightCell ctx width)).eventTrace path.1 ++ _) = _
  rw [Reduction.quantumEvents_append, row_preparation_quantumEvents, List.nil_append]

/-- The unchanged child quantum duration belongs to this same complete chronological path. -/
lemma row_quantumDepth (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).Path) :
    (program layout selector physical sameWires coefficient modulus).depth
      Resource.Event.quantumDuration path =
        (Capacity.program (ctx := weightCtx ctx width) physical sameWires (frame layout selector)
          (underWeight modulus width) (NativePower.wordRead (weightCell ctx width))).depth
            Resource.Event.quantumDuration path.2 := by
  change (preparation selector (underWeight coefficient width) (underWeight modulus width)
    (weightCell ctx width)).depth Resource.Event.quantumDuration path.1 + _ = _
  rw [row_preparation_quantumDepth, Nat.zero_add]
  rfl

/-- Both earlier multiply scratch cells are released before the later row cells reach their peak. -/
lemma row_program_resident_le (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).Path) :
    (program layout selector physical sameWires coefficient modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (6 * width + 1)) + ctx.residentSpace := by
  rcases path with ⟨⟨loadPath, multiplyPath⟩, rowPath⟩
  have loaded := ConstantWord.constantWord_resident_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (weightCell ctx width)
    (2 ^ selector.val) loadPath
  have multiplied := NativePower.nativePower_scopedMultiply_resident
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (underWeight coefficient width) (NativePower.wordRead (weightCell ctx width))
    (underWeight modulus width) (weightCell ctx width) multiplyPath
  have reduced := Capacity.capacity_program_resident_le (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) rowPath
  simp only [program, Circuit.peakResidentSpace_workspace,
    Circuit.peakResidentSpace_seq, preparation]
  refine SpacePool.max_le ?_ (SpacePool.max_le (SpacePool.max_le ?_ ?_) ?_)
  all_goals
    intro axis
    have first := loaded axis
    have middle := congrArg (fun pool => pool axis) multiplied
    have last := reduced axis
    cases axis <;> simp only [weightCtx,
      RuntimeCtx.residentSpace_addWorkspace, SpacePool.ofShape, CShape.bitWidth,
      Pi.add_apply, NativePower.additionalSpace] at * <;> omega

/-- Both earlier multiply scratch cells are released before the later row cells reach their peak. -/
lemma row_program_auxiliary_le (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).Path) :
    (program layout selector physical sameWires coefficient modulus).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (6 * width + 1)) + ctx.auxiliarySpace := by
  rcases path with ⟨⟨loadPath, multiplyPath⟩, rowPath⟩
  have loaded := ConstantWord.constantWord_auxiliary_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (weightCell ctx width)
    (2 ^ selector.val) loadPath
  have multiplied := NativePower.nativePower_scopedMultiply_auxiliary
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (underWeight coefficient width) (NativePower.wordRead (weightCell ctx width))
    (underWeight modulus width) (weightCell ctx width) multiplyPath
  have reduced := Capacity.capacity_program_auxiliary_le (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) rowPath
  simp only [program, Circuit.peakAuxiliarySpace_workspace,
    Circuit.peakAuxiliarySpace_seq, preparation]
  refine SpacePool.max_le ?_ (SpacePool.max_le (SpacePool.max_le ?_ ?_) ?_)
  all_goals
    intro axis
    have first := loaded axis
    have middle := congrArg (fun pool => pool axis) multiplied
    have last := reduced axis
    cases axis <;> simp only [weightCtx,
      RuntimeCtx.auxiliarySpace_addWorkspace, SpacePool.ofShape, CShape.bitWidth,
      Pi.add_apply, NativePower.additionalSpace] at * <;> omega

/-- Every retained real row pays the basis loader, three product operations and measured row work.
-/
lemma row_actual_classical (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := program layout selector physical sameWires coefficient modulus
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      (code.eventTrace (chosen.2.2.record original outcome).2) ≤ 2 * width + 13 := by
  dsimp only
  intro original outcome
  let first := preparationStep (oracles := oracles) (services := services) selector
    (underWeight coefficient width) (underWeight modulus width) (weightCell ctx width)
    (entered original.1 width)
  have loaded := row_preparation_classical selector (underWeight coefficient width)
    (underWeight modulus width) (weightCell ctx width) first.2
  let tail := selected layout selector physical sameWires modulus environment
  let : Fintype tail.1 := tail.2.1
  have reduced := Capacity.capacity_actual_classicalOperations (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) environment (first.1, original.2) outcome.2
  rw [row_actual_record]
  change Reduction.classicalOperations
    ((preparation selector (underWeight coefficient width) (underWeight modulus width)
      (weightCell ctx width)).eventTrace first.2 ++
      (Capacity.program (ctx := weightCtx ctx width) physical sameWires (frame layout selector)
        (underWeight modulus width) (NativePower.wordRead (weightCell ctx width))).eventTrace
        ((selected layout selector physical sameWires modulus environment).2.2.record
          (first.1, original.2) outcome.2).2) ≤ _
  rw [Reduction.classicalOperations_append]
  exact (Nat.add_le_add loaded reduced).trans (by omega)

/-- Every nonzero actual row retains the same original fine native coordinates and quantum time. -/
lemma row_actual_fine (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    let code := program layout selector physical sameWires coefficient modulus
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      Capacity.FineResources width (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have represented :
      (storedWord (underWeight modulus width)
        (prepared (oracles := oracles) (services := services)
          selector coefficient modulus store)).toNat = (store.read modulus).toNat := by
    rw [Capacity.capacity_storedWord_toNat, row_prepared_read]
  have fine := Capacity.capacity_actual_fine (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) environment
    (prepared (oracles := oracles) (services := services) selector coefficient modulus store)
    (by simpa only [represented] using fitted) hidden outcome.2
  rcases fine with zero | fine
  · left
    exact (row_actual_operator layout selector physical sameWires coefficient modulus
      environment (store, hidden) outcome).trans zero
  · right
    rw [Capacity.FineResources, row_quantumEvents, row_quantumDepth]
    exact fine

/-- Positive complete output blocks derive a nonzero real row under the original fitted input read.
-/
lemma row_supported_block_fine (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (fitted : ∀ original, 0 < (state.block original).mass →
      (original.1.read modulus).toNat ≤ 2 ^ width)
    (result : Store ctx × (services.HiddenState × (History ×
      (program (oracles := oracles) (services := services)
        layout selector physical sameWires coefficient modulus).Path)))
    (positive : 0 < (((program layout selector physical sameWires coefficient modulus).execute
      environment Reference state).block result).mass) :
    Capacity.FineResources width
      ((program layout selector physical sameWires coefficient modulus).eventTrace result.2.2.2)
      ((program layout selector physical sameWires coefficient modulus).depth
        Resource.Event.quantumDuration result.2.2.2) := by
  let chosen := actual layout selector physical sameWires coefficient modulus environment
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference state result positive
  have bounded := row_actual_fine layout selector physical sameWires coefficient modulus
    environment original.1 (fitted original inputPositive) original.2.1 outcome
  have fine := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact fine

/-- Actual AlgorithmRun support, without a caller branch certificate, has the original fine bound.
-/
lemma row_run_supports_fine (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    {shape : CShape} (output : Output ctx shape)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register)
    (input : ExecutionState (Store ctx × services.HiddenState) (ctx.register.prod Reference))
    (fitted : ∀ original, 0 < (input.block original).mass →
      (original.1.read modulus).toNat ≤ 2 ^ width) :
    let run : AlgorithmRun (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx shape := ⟨program layout selector physical sameWires coefficient modulus, output⟩
    ∀ path, run.Supports environment Reference input path →
      Capacity.FineResources width (run.code.eventTrace path)
        (run.code.depth Resource.Event.quantumDuration path) := by
  classical
  dsimp only
  intro path supported
  let initial := input.mapClassical (fun value => (value.1, (value.2, value.1)))
  let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
    program layout selector physical sameWires coefficient modulus
  change 0 < (((code.execute environment Reference initial).mapClassical
    (fun record => record.2.2.2)).block path).mass at supported
  obtain ⟨result, samePath, positive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff
      (code.execute environment Reference initial) (fun record => record.2.2.2) path).mp supported
  have represented : ∀ original, 0 < (initial.block original).mass →
      (original.1.read modulus).toNat ≤ 2 ^ width := by
    intro original positive
    obtain ⟨source, same, sourcePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff input
        (fun value => (value.1, (value.2, value.1))) original).mp positive
    have store := congrArg Prod.fst same
    rw [← store]
    exact fitted source sourcePositive
  have bounded := row_supported_block_fine layout selector physical sameWires coefficient modulus
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded

private lemma row_original_resources_congr (layout : Capacity.Frame encoding width)
    (physical : QubitLayout encoding.width) (modulus : Nat) (weight : BitVec width)
    (first second : List (Resource.Event
      (.quantum AlgorithmGate.model oracles BitWord.model services))) (time : Nat)
    (same : Reduction.quantumEvents first = Reduction.quantumEvents second) :
    Capacity.CapacityResources layout physical modulus weight first time ↔
      Capacity.CapacityResources layout physical modulus weight second time := by
  cases width with
  | zero => simp only [Capacity.CapacityResources, same]
  | succ width =>
      cases width with
      | zero => simp only [Capacity.CapacityResources, Capacity.DyadicResources, same]
      | succ width =>
          simp only [Capacity.CapacityResources, Capacity.DyadicResources,
            Scope.OriginalResources, same]

/-- The same actual row keeps its original measured-word witness and stronger bounds. -/
lemma row_actual_original_resources (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    let code := program layout selector physical sameWires coefficient modulus
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      Capacity.CapacityResources (frame layout selector) physical (store.read modulus).toNat
        (weightValue (oracles := oracles) (services := services) selector coefficient modulus store)
        (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have represented :
      (storedWord (underWeight modulus width)
        (prepared (oracles := oracles) (services := services)
          selector coefficient modulus store)).toNat = (store.read modulus).toNat := by
    rw [Capacity.capacity_storedWord_toNat, row_prepared_read]
  have resource := Capacity.capacity_actual_resources (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) environment
    (prepared (oracles := oracles) (services := services) selector coefficient modulus store)
    (by simpa only [represented] using fitted) hidden outcome.2
  rcases resource with zero | resource
  · left
    exact (row_actual_operator layout selector physical sameWires coefficient modulus
      environment (store, hidden) outcome).trans zero
  · right
    rw [row_quantumDepth]
    apply (row_original_resources_congr (frame layout selector) physical _ _ _ _ _
      (row_quantumEvents layout selector physical sameWires coefficient modulus _)).mpr
    rw [represented] at resource
    exact resource

/-- A safe all-path event envelope includes the paid loader and even impossible retained row tags.
-/
lemma row_program_allPath_count (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).Path) :
    ((program layout selector physical sameWires coefficient modulus).eventTrace path).length ≤
      90 * width + 14 := by
  have loaded := loader_length (weightCell ctx width)
    (List.ofFn (ConstantWord.constantBits width (2 ^ selector.val))) path.1.1
  rw [List.length_ofFn] at loaded
  have reduced := Capacity.capacity_program_allPath_count (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) path.2
  change (((ConstantWord.circuit
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (weightCell ctx width) (2 ^ selector.val)).eventTrace path.1.1 ++
    (NativePower.scopedMultiply
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (underWeight coefficient width)
      (NativePower.wordRead (weightCell ctx width)) (underWeight modulus width)
      (weightCell ctx width)).eventTrace path.1.2) ++ _).length ≤ _
  rw [List.length_append, List.length_append, NativePower.nativePower_scopedMultiply_eventTrace]
  change _ + 3 + _ ≤ _
  dsimp only [ConstantWord.circuit]
  omega

/-- The same all-path envelope preserves the child quantum duration without charging classical ops.
-/
lemma row_program_allPath_quantumDepth (layout : Measured.Layout encoding width)
    (selector : Fin width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      layout selector physical sameWires coefficient modulus).Path) :
    (program layout selector physical sameWires coefficient modulus).depth
      Resource.Event.quantumDuration path ≤ 88 * width + 11 := by
  rw [row_quantumDepth]
  exact Capacity.capacity_program_allPath_quantumDepth (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) path.2

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row
