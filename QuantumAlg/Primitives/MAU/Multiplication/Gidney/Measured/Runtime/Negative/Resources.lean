/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Arithmetic

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Resources

/-!
# Paid negative preparation and unchanged same-record quantum MAC resources

The five native arithmetic operations, both real lexical scopes and all
stored syntax nodes count. The shorter scratch ends before the quantum
MAC begins. Strong odd-modulus bounds use the actual same nonzero record;
all syntactic arms retain their independent safe envelope and code size.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Five stored native leaves, four compositions and one actual scratch scope all count. -/
lemma negative_prepare_size (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (prepare (oracles := oracles) (services := services) coefficient modulus output).size = 10 := by
  simp only [prepare, body, Circuit.circuit_workspace_size, Circuit.circuit_seq_size,
    BitWord.instruction, Circuit.circuit_classical_size]

/-- The full stored syntax adds only the real five-op preparation and its two lexical scopes. -/
lemma negative_program_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).size ≤
        width * (MAC.rowSizeBound width + 1) + 1 + (if width = 0 then 0 else 12) := by
  cases width with
  | zero => exact Nat.le_refl 1
  | succ width =>
      have bounded := MAC.mac_program_size (width := width + 1) (oracles := oracles)
        (services := services) (ctx := Row.weightCtx ctx (width + 1)) physical sameWires layout
        (NativePower.wordRead (Row.weightCell ctx (width + 1)))
        (Row.underWeight modulus (width + 1))
      rw [program, positiveProgram, Circuit.circuit_workspace_size, Circuit.circuit_seq_size,
        negative_prepare_size]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      omega

/-- Every preparation path pays exactly the same five real native classical instructions. -/
lemma negative_prepare_classical (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    Reduction.classicalOperations ((prepare coefficient modulus output).eventTrace path) = 5 := rfl

/-- No quantum event is assigned to these real classical operations. -/
lemma negative_prepare_quantumEvents (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    Reduction.quantumEvents ((prepare coefficient modulus output).eventTrace path) = [] := rfl

/-- Quantum duration is zero for this prefix; arbitrary classical durations are still charged. -/
lemma negative_prepare_quantumDepth (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    (prepare coefficient modulus output).depth Resource.Event.quantumDuration path = 0 := rfl

/-- The complete prefix records exactly five events, independently of their native durations. -/
lemma negative_prepare_count (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    ((prepare coefficient modulus output).eventTrace path).length = 5 := rfl

/-- Every complete positive-capacity path retains exactly its actual MAC child's quantum events. -/
lemma negative_positive_quantumEvents (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (positiveProgram (oracles := oracles) (services := services) (width := width)
      layout physical sameWires coefficient modulus).Path) :
    Reduction.quantumEvents
      ((positiveProgram layout physical sameWires coefficient modulus).eventTrace path) =
        Reduction.quantumEvents ((MAC.program (ctx := Row.weightCtx ctx width) (width := width)
          physical sameWires layout (NativePower.wordRead (Row.weightCell ctx width))
          (Row.underWeight modulus width)).eventTrace path.2) := by
  change Reduction.quantumEvents
    ((prepare (Row.underWeight coefficient width) (Row.underWeight modulus width)
      (Row.weightCell ctx width)).eventTrace path.1 ++ _) = _
  rw [Reduction.quantumEvents_append, negative_prepare_quantumEvents, List.nil_append]

/-- The same complete positive path has exactly its actual MAC child's quantum duration. -/
lemma negative_positive_quantumDepth (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (positiveProgram (oracles := oracles) (services := services) (width := width)
      layout physical sameWires coefficient modulus).Path) :
    (positiveProgram layout physical sameWires coefficient modulus).depth
      Resource.Event.quantumDuration path =
        (MAC.program (ctx := Row.weightCtx ctx width) (width := width)
          physical sameWires layout (NativePower.wordRead (Row.weightCell ctx width))
          (Row.underWeight modulus width)).depth Resource.Event.quantumDuration path.2 := by
  change (prepare (Row.underWeight coefficient width) (Row.underWeight modulus width)
    (Row.weightCell ctx width)).depth Resource.Event.quantumDuration path.1 + _ = _
  rw [negative_prepare_quantumDepth, Nat.zero_add]
  rfl

/-- Every actual positive-capacity record pays the five prefix instructions and real MAC work. -/
lemma negative_positive_classical (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual (width := width) layout physical sameWires
      coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((positiveProgram layout physical sameWires coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤ width * (2 * width + 13) + 5 := by
  dsimp only
  intro original outcome
  let first := prepareActual (Row.underWeight coefficient width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) environment
  let last := MAC.actual (width := width) (ctx := Row.weightCtx ctx width)
    physical sameWires environment layout (NativePower.wordRead (Row.weightCell ctx width))
    (Row.underWeight modulus width)
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  change Reduction.classicalOperations
    ((prepare (Row.underWeight coefficient width) (Row.underWeight modulus width)
      (Row.weightCell ctx width)).eventTrace
        (first.2.2.record (Row.entered original.1 width, original.2) outcome.1).2 ++
      (MAC.program (ctx := Row.weightCtx ctx width) (width := width) physical sameWires layout
        (NativePower.wordRead (Row.weightCell ctx width))
        (Row.underWeight modulus width)).eventTrace
        (last.2.2.record (prepared coefficient modulus original.1, original.2) outcome.2).2) ≤ _
  rw [Reduction.classicalOperations_append, negative_prepare_classical, Nat.add_comm 5]
  exact Nat.add_le_add_right (MAC.mac_actual_classical (width := width)
    (ctx := Row.weightCtx ctx width) physical sameWires layout
    (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)
    environment _ outcome.2) 5

/-- Width zero is the genuine identity, while every positive width pays all five prefix writes. -/
lemma negative_actual_classical (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((program physical sameWires layout coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          width * (2 * width + 13) + (if width = 0 then 0 else 5) := by
  cases width with
  | zero => intros; exact Nat.le_refl 0
  | succ width =>
      exact negative_positive_classical layout physical sameWires coefficient modulus environment


/-- The native body retains exactly its existing classical and quantum context. -/
private lemma body_resident (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (body (oracles := oracles) (services := services)
      coefficient modulus scratch output).Path) :
    (body coefficient modulus scratch output).peakResidentSpace path ≤ ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_classical _ path.1).le
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (Circuit.peakResidentSpace_classical _ path.2.1).le
    · refine (Circuit.peakResidentSpace_seq _ _ path.2.2).le.trans
        (SpacePool.max_le ?_ ?_)
      · exact (Circuit.peakResidentSpace_classical _ path.2.2.1).le
      · exact (Circuit.peakResidentSpace_seq _ _ path.2.2.2).le.trans
          (SpacePool.max_le (Circuit.peakResidentSpace_classical _ path.2.2.2.1).le
            (Circuit.peakResidentSpace_classical _ path.2.2.2.2).le)

/-- Only the real extended scratch adds to the preparation's live resident cells. -/
lemma negative_prepare_resident (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    (prepare coefficient modulus output).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (width + 1)) + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_workspace _ _ _ _ path).le.trans
    (SpacePool.max_le ?_ ?_)
  · intro axis
    exact Nat.le_add_left _ _
  · refine (body_resident _ _ _ _ path).trans ?_
    intro axis
    cases axis <;> simp only [RuntimeCtx.residentSpace_addWorkspace,
      SpacePool.ofShape, CShape.bitWidth, Pi.add_apply] <;> omega

/-- Scope lifetimes bound total resident storage without adding a quantum system. -/
lemma negative_program_resident (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else 7 * width + 1)) + ctx.residentSpace := by
  cases width with
  | zero =>
      refine (Circuit.peakResidentSpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      have first := negative_prepare_resident (oracles := oracles) (services := services)
        (Row.underWeight coefficient (width + 1)) (Row.underWeight modulus (width + 1))
        (Row.weightCell ctx (width + 1)) path.1
      have last := MAC.mac_program_resident (width := width + 1)
        (oracles := oracles) (services := services) (ctx := Row.weightCtx ctx (width + 1))
        physical sameWires layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
        (Row.underWeight modulus (width + 1)) path.2
      refine (Circuit.peakResidentSpace_workspace _ _ _ _ path).le.trans
        (SpacePool.max_le ?_ ?_)
      · intro axis
        exact Nat.le_add_left _ _
      · refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
        all_goals
          intro axis
          have preparedBound := first axis
          have macBound := last axis
          cases axis <;> simp only [Row.weightCtx, RuntimeCtx.residentSpace_addWorkspace,
            SpacePool.ofShape, CShape.bitWidth, Pi.add_apply, Nat.add_eq_zero_iff,
            Nat.one_ne_zero, and_false, ite_false] at * <;> omega


/-- The native body retains exactly its existing classical and quantum context. -/
private lemma body_auxiliary (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (body (oracles := oracles) (services := services)
      coefficient modulus scratch output).Path) :
    (body coefficient modulus scratch output).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakAuxiliarySpace_classical _ path.1).le
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (Circuit.peakAuxiliarySpace_classical _ path.2.1).le
    · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2.2).le.trans
        (SpacePool.max_le ?_ ?_)
      · exact (Circuit.peakAuxiliarySpace_classical _ path.2.2.1).le
      · exact (Circuit.peakAuxiliarySpace_seq _ _ path.2.2.2).le.trans
          (SpacePool.max_le (Circuit.peakAuxiliarySpace_classical _ path.2.2.2.1).le
            (Circuit.peakAuxiliarySpace_classical _ path.2.2.2.2).le)

/-- Only the real extended scratch adds to the preparation's live auxiliary cells. -/
lemma negative_prepare_auxiliary (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    (prepare coefficient modulus output).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (width + 1)) + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_workspace _ _ _ _ path).le.trans
    (SpacePool.max_le ?_ ?_)
  · intro axis
    exact Nat.le_add_left _ _
  · refine (body_auxiliary _ _ _ _ path).trans ?_
    intro axis
    cases axis <;> simp only [RuntimeCtx.auxiliarySpace_addWorkspace,
      SpacePool.ofShape, CShape.bitWidth, Pi.add_apply] <;> omega

/-- Scope lifetimes bound total auxiliary storage without adding a quantum system. -/
lemma negative_program_auxiliary (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else 7 * width + 1)) + ctx.auxiliarySpace := by
  cases width with
  | zero =>
      refine (Circuit.peakAuxiliarySpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      have first := negative_prepare_auxiliary (oracles := oracles) (services := services)
        (Row.underWeight coefficient (width + 1)) (Row.underWeight modulus (width + 1))
        (Row.weightCell ctx (width + 1)) path.1
      have last := MAC.mac_program_auxiliary (width := width + 1)
        (oracles := oracles) (services := services) (ctx := Row.weightCtx ctx (width + 1))
        physical sameWires layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
        (Row.underWeight modulus (width + 1)) path.2
      refine (Circuit.peakAuxiliarySpace_workspace _ _ _ _ path).le.trans
        (SpacePool.max_le ?_ ?_)
      · intro axis
        exact Nat.le_add_left _ _
      · refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
        all_goals
          intro axis
          have preparedBound := first axis
          have macBound := last axis
          cases axis <;> simp only [Row.weightCtx, RuntimeCtx.auxiliarySpace_addWorkspace,
            SpacePool.ofShape, CShape.bitWidth, Pi.add_apply, Nat.add_eq_zero_iff,
            Nat.one_ne_zero, and_false, ite_false] at * <;> omega

/-- Every stored path includes its real prefix, even if its measured MAC operator is zero. -/
lemma negative_program_allPath_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    ((program physical sameWires layout coefficient modulus).eventTrace path).length ≤
      width * (90 * width + 14) + (if width = 0 then 0 else 5) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      have bounded := MAC.mac_program_allPath_count (width := width + 1)
        (oracles := oracles) (services := services) (ctx := Row.weightCtx ctx (width + 1))
        physical sameWires layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
        (Row.underWeight modulus (width + 1)) path.2
      change List.length ((prepare (Row.underWeight coefficient (width + 1))
        (Row.underWeight modulus (width + 1)) (Row.weightCell ctx (width + 1))).eventTrace
        path.1 ++ _) ≤ _
      rw [List.length_append, negative_prepare_count]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      omega

/-- Every path retains the original MAC quantum envelope and all real preparation work. -/
lemma negative_program_allPath_quantumDepth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).depth Resource.Event.quantumDuration
      path ≤ width * (88 * width + 11) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact (negative_positive_quantumDepth layout physical sameWires coefficient modulus path).le
        |>.trans (MAC.mac_program_allPath_quantumDepth (width := width + 1)
          (oracles := oracles) (services := services) (ctx := Row.weightCtx ctx (width + 1))
          physical sameWires layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
          (Row.underWeight modulus (width + 1)) path.2)

/-- The original odd quantum budget is retained; only five real classical prefix operations add. -/
def OddBounds (width : Nat)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
      ResourcePool.scale width (MAC.oddRowPool (oracles := oracles) (services := services) width) ∧
    time ≤ width * MAC.oddRowTime width ∧
    Reduction.classicalOperations events ≤ width * (2 * width + 13) + 5

/-- Nonzero actual positive-capacity records retain precisely the old strong odd quantum bounds. -/
lemma negative_positive_odd_bounds (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 3 ≤ width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ width)
    (odd : (BitVec.ofNat width (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := positiveActual (width := width) layout physical sameWires
      coefficient modulus environment
    let code := positiveProgram (width := width) layout physical sameWires coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds width (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have sameModulus := negative_prepared_read coefficient modulus store modulus
  let extendedWires : physical.toQuantum.wires =
      (Row.weightCtx ctx width).quantumLayout.wires := by exact sameWires
  rcases MAC.mac_actual_odd_bounds (width := width) (ctx := Row.weightCtx ctx width)
    physical extendedWires layout large (NativePower.wordRead (Row.weightCell ctx width))
    (Row.underWeight modulus width) environment (prepared coefficient modulus store)
    (by rw [sameModulus]; exact positive) (by rw [sameModulus]; exact strict)
    (by rw [sameModulus]; exact odd) hidden outcome.2 with zero | bounded
  · left
    rw [negative_positive_operator]
    exact zero
  · right
    refine ⟨?_, ?_, negative_positive_classical layout physical sameWires coefficient modulus
      environment (store, hidden) outcome⟩
    · rw [negative_positive_quantumEvents]
      exact bounded.1
    · rw [negative_positive_quantumDepth]
      exact bounded.2.1

/-- Every nonzero complete negative MAC record preserves the source's strong odd quantum budget. -/
lemma negative_actual_odd_bounds (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 3 ≤ width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ width)
    (odd : (BitVec.ofNat width (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    let code := program physical sameWires layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds width (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  cases width with
  | zero => omega
  | succ width =>
      exact negative_positive_odd_bounds physical sameWires layout large coefficient modulus
        environment store positive strict odd

/-- Positive full output blocks derive their actual nonzero record and its original odd budget. -/
lemma negative_supported_block_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 3 ≤ width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (domain : ∀ original, 0 < (state.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true)
    (result : Store ctx × (services.HiddenState × (History ×
      (program (oracles := oracles) (services := services)
        physical sameWires layout coefficient modulus).Path)))
    (positive : 0 < (((program physical sameWires layout coefficient modulus).execute
      environment Reference state).block result).mass) :
    OddBounds width
      ((program physical sameWires layout coefficient modulus).eventTrace result.2.2.2)
      ((program physical sameWires layout coefficient modulus).depth
        Resource.Event.quantumDuration result.2.2.2) := by
  let chosen := actual physical sameWires environment layout coefficient modulus
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference state result positive
  have valid := domain original inputPositive
  have bounded := negative_actual_odd_bounds physical sameWires layout large coefficient modulus
    environment original.1 valid.1 valid.2.1 valid.2.2 original.2.1 outcome
  have resources := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resources

/-- Actual AlgorithmRun support entails the strong original quantum bound and real classical cost.
-/
lemma negative_run_supports_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 3 ≤ width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    {shape : CShape} (output : Output ctx shape)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register)
    (input : ExecutionState (Store ctx × services.HiddenState) (ctx.register.prod Reference))
    (domain : ∀ original, 0 < (input.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true) :
    let run : AlgorithmRun (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx shape := ⟨program physical sameWires layout coefficient modulus, output⟩
    ∀ path, run.Supports environment Reference input path →
      OddBounds width (run.code.eventTrace path)
        (run.code.depth Resource.Event.quantumDuration path) := by
  classical
  dsimp only
  intro path supported
  let initial := input.mapClassical (fun value => (value.1, (value.2, value.1)))
  let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
    program physical sameWires layout coefficient modulus
  change 0 < (((code.execute environment Reference initial).mapClassical
    (fun record => record.2.2.2)).block path).mass at supported
  obtain ⟨result, samePath, positive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff
      (code.execute environment Reference initial) (fun record => record.2.2.2) path).mp supported
  have represented : ∀ original, 0 < (initial.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true := by
    intro original positive
    obtain ⟨source, same, sourcePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff input
        (fun value => (value.1, (value.2, value.1))) original).mp positive
    have store := congrArg Prod.fst same
    rw [← store]
    exact domain source sourcePositive
  have bounded := negative_supported_block_odd physical sameWires layout large coefficient modulus
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded


end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative
