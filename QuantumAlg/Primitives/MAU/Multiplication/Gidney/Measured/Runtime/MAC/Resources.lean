/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Arithmetic
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Accumulate.Resources

/-!
# Actual runtime MAC resources, syntax and peak storage

All public-width rows pay their real basis loaders and modular products.
Sequential scopes reuse classical cells, while syntax charges every stored
arm. Fine quantum witnesses refer to the same retained row records.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC

noncomputable section

open Execution Execution.Instrument
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

/-- Complete row syntax includes both runtime modulus arms and the actual paid basis loader. -/
def rowSizeBound (width : Nat) : Nat :=
  516 * width + 92 * (width - 1) + 2 * (width - 2) + 159

/-- Every fixed source-order row and every sequence node are charged independently. -/
lemma mac_prefix_size (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat)
    (bounded : count ≤ width) :
    (prefixProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus count bounded).size ≤
        count * (rowSizeBound width + 1) + 1 := by
  induction count with
  | zero =>
      rw [prefixProgram, Circuit.circuit_id_size]
      omega
  | succ count ih =>
      rw [prefixProgram, Circuit.circuit_seq_size, Nat.succ_mul]
      have first := ih (by omega)
      have last := Row.row_program_size (oracles := oracles) (services := services)
        layout ⟨count, by omega⟩ physical sameWires coefficient modulus
      change _ ≤ rowSizeBound width at last
      omega

/-- The full fixed-capacity program stores all arms even when a retained operator is zero. -/
lemma mac_program_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).size ≤
        width * (rowSizeBound width + 1) + 1 := by
  cases width with
  | zero => exact Nat.le_refl 1
  | succ width => exact mac_prefix_size layout physical sameWires coefficient modulus _ le_rfl

/-- Released row temporaries are reused; source-order composition adds no simultaneous storage. -/
lemma mac_prefix_resident (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat)
    (bounded : count ≤ width)
    (path : (prefixProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus count bounded).Path) :
    (prefixProgram layout physical sameWires coefficient modulus count bounded).peakResidentSpace
      path ≤ SpacePool.ofShape (.bits (6 * width + 1)) + ctx.residentSpace := by
  induction count with
  | zero =>
      refine (Circuit.peakResidentSpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ count ih =>
      exact (Circuit.peakResidentSpace_seq
        (prefixProgram layout physical sameWires coefficient modulus count (by omega))
        (Row.program layout ⟨count, by omega⟩ physical sameWires coefficient modulus) path).le.trans
          (SpacePool.max_le (ih (by omega) path.1)
            (Row.row_program_resident_le layout ⟨count, by omega⟩ physical sameWires
              coefficient modulus path.2))

/-- The same row temporaries have the matching auxiliary lifetime, with no new quantum systems. -/
lemma mac_prefix_auxiliary (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat)
    (bounded : count ≤ width)
    (path : (prefixProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus count bounded).Path) :
    (prefixProgram layout physical sameWires coefficient modulus count bounded).peakAuxiliarySpace
      path ≤ SpacePool.ofShape (.bits (6 * width + 1)) + ctx.auxiliarySpace := by
  induction count with
  | zero =>
      refine (Circuit.peakAuxiliarySpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ count ih =>
      exact (Circuit.peakAuxiliarySpace_seq
        (prefixProgram layout physical sameWires coefficient modulus count (by omega))
        (Row.program layout ⟨count, by omega⟩ physical sameWires coefficient modulus) path).le.trans
          (SpacePool.max_le (ih (by omega) path.1)
            (Row.row_program_auxiliary_le layout ⟨count, by omega⟩ physical sameWires
              coefficient modulus path.2))

/-- Every actual prefix pays its real loaders, products and measured-row classical work.
-/
lemma mac_prefix_actual_classical (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (count : Nat) (bounded : count ≤ width) :
    let chosen := prefixActual layout physical sameWires coefficient modulus environment
      count bounded
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((prefixProgram layout physical sameWires coefficient modulus count bounded).eventTrace
        (chosen.2.2.record original outcome).2) ≤ count * (2 * width + 13) := by
  induction count with
  | zero =>
      intros
      simp [prefixProgram, Circuit.eventTrace, Reduction.classicalOperations]
  | succ count ih =>
      dsimp only
      intro original outcome
      let first := prefixActual layout physical sameWires coefficient modulus environment
        count (by omega)
      let last := Row.actual layout ⟨count, by omega⟩ physical sameWires coefficient modulus
        environment
      let : Fintype first.1 := first.2.1
      let : Fintype last.1 := last.2.1
      change Reduction.classicalOperations
        ((prefixProgram layout physical sameWires coefficient modulus count (by omega)).eventTrace
          (first.2.2.record original outcome.1).2 ++
            (Row.program layout ⟨count, by omega⟩ physical sameWires coefficient modulus).eventTrace
              (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2).2) ≤ _
      rw [Reduction.classicalOperations_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega) original outcome.1)
        (Row.row_actual_classical layout ⟨count, by omega⟩ physical sameWires coefficient
          modulus environment _ outcome.2)

/-- The complete actual MAC pays the independent public-width classical budget. -/
lemma mac_actual_classical (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((program physical sameWires layout coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤ width * (2 * width + 13) := by
  cases width with
  | zero => intros; exact Nat.le_refl 0
  | succ width =>
      exact mac_prefix_actual_classical layout physical sameWires coefficient modulus
        environment _ le_rfl

/-- Every row retains its exact original resource witness, including all small-capacity cases. -/
def OriginalResources (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (count : Nat) → count ≤ width →
      List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)) →
        Nat → Prop
  | 0, _, events, time => Reduction.quantumEvents events = [] ∧ time = 0
  | count + 1, bounded, events, time =>
      ∃ first last firstTime lastTime,
        Reduction.quantumEvents events = Reduction.quantumEvents (first ++ last) ∧
        time = firstTime + lastTime ∧
        OriginalResources layout physical coefficient modulus store count (by omega)
          first firstTime ∧
        Capacity.CapacityResources (Row.frame layout ⟨count, by omega⟩) physical
          (store.read modulus).toNat
          (Row.weightValue (oracles := oracles) (services := services)
            ⟨count, by omega⟩ coefficient modulus store) last lastTime

/-- Nonzero actual prefixes preserve the original resource witness for every same-record row. -/
lemma mac_prefix_actual_original_resources (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (count : Nat)
    (bounded : count ≤ width) :
    let code := prefixProgram layout physical sameWires coefficient modulus count bounded
    let chosen := prefixActual layout physical sameWires coefficient modulus environment
      count bounded
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OriginalResources layout physical coefficient modulus store count bounded
        (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  induction count with
  | zero => intros; exact Or.inr ⟨rfl, rfl⟩
  | succ count ih =>
      dsimp only
      intro hidden outcome
      let first := prefixActual layout physical sameWires coefficient modulus environment
        count (by omega)
      let last := Row.actual layout ⟨count, by omega⟩ physical sameWires coefficient modulus
        environment
      let : Fintype first.1 := first.2.1
      let : Fintype last.1 := last.2.1
      have restored := mac_prefix_actual_state layout physical sameWires coefficient modulus
        environment count (by omega) (store, hidden) outcome.1
      let chosen := prefixActual layout physical sameWires coefficient modulus environment
        (count + 1) bounded
      let : Fintype chosen.1 := chosen.2.1
      have operatorEq : chosen.2.2.operator (store, hidden) outcome =
              last.2.2.operator (store, hidden) outcome.2 *
                first.2.2.operator (store, hidden) outcome.1 := by
        change last.2.2.operator (first.2.2.record (store, hidden) outcome.1).1 outcome.2 * _ = _
        rw [restored]
      rcases ih (by omega) hidden outcome.1 with zero | firstResources
      · exact Or.inl (operatorEq.trans (by rw [zero, mul_zero]))
      rcases Row.row_actual_original_resources layout ⟨count, by omega⟩ physical sameWires
        coefficient modulus environment store fitted hidden outcome.2 with zero | lastResources
      · exact Or.inl (operatorEq.trans (by rw [zero, zero_mul]))
      right
      let firstCode := prefixProgram (oracles := oracles) (services := services)
        layout physical sameWires coefficient modulus count (by omega)
      let lastCode := Row.program (oracles := oracles) (services := services)
        layout ⟨count, by omega⟩ physical sameWires coefficient modulus
      refine ⟨firstCode.eventTrace (first.2.2.record (store, hidden) outcome.1).2,
        lastCode.eventTrace (last.2.2.record (store, hidden) outcome.2).2,
        firstCode.depth Resource.Event.quantumDuration
          (first.2.2.record (store, hidden) outcome.1).2,
        lastCode.depth Resource.Event.quantumDuration
          (last.2.2.record (store, hidden) outcome.2).2, ?_, ?_, firstResources, lastResources⟩
      · change Reduction.quantumEvents
          (firstCode.eventTrace (first.2.2.record (store, hidden) outcome.1).2 ++
            lastCode.eventTrace
              (last.2.2.record (first.2.2.record (store, hidden) outcome.1).1 outcome.2).2) = _
        rw [restored]
      · change firstCode.depth Resource.Event.quantumDuration
          (first.2.2.record (store, hidden) outcome.1).2 +
          lastCode.depth Resource.Event.quantumDuration
            (last.2.2.record (first.2.2.record (store, hidden) outcome.1).1 outcome.2).2 = _
        rw [restored]

/-- The original odd-modulus per-row pool, with separate quantum gate and measurement
coordinates. -/
def oddRowPool (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  Addition.Gidney.Measured.Instruction.coordinatePool oracles BitWord.model services
    (14 * width - 23) (54 * width - 90) (12 * width - 16) (2 * (width - 2))

/-- The original independent odd-modulus quantum time bound per actual row. -/
def oddRowTime (width : Nat) : Nat :=
  (14 * width - 23) + (54 * width - 90) + (12 * width - 16)

private lemma original_strict_odd
    (layout : Addition.Gidney.Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (large : 3 ≤ width) (physical : QubitLayout encoding.width)
    (modulus offset : BitVec width) (odd : modulus.getLsbD 0 = true)
    (canonical : offset.toNat < modulus.toNat)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat)
    (actual : Scope.OriginalResources layout wide physical modulus offset events time) :
    ResourcePool.ofList (Reduction.quantumEvents events) ≤
        oddRowPool (oracles := oracles) (services := services) width ∧ time ≤ oddRowTime width := by
  obtain ⟨inner, same, output, store, outcomes, trace, depth⟩ := actual
  let word := layout.modularWord wide modulus offset
  let code :=
    Addition.Gidney.Measured.Instruction.wordCircuit
      (oracles := oracles) (operations := BitWord.model)
    (services := services) physical same output word
  let path := (Addition.Gidney.Measured.Instruction.wordActualRecord (oracles := oracles)
    (operations := BitWord.model) (services := services) physical same output word store outcomes).2
  have toffoli : Addition.Gidney.Measured.Instruction.wordToffoliCount word ≤ 14 * width - 23 := by
    by_cases zero : offset = 0
    · subst offset
      rw [Addition.Gidney.Measured.Reduction.Layout.modularWord_zero_toffoli]
      exact Nat.zero_le _
    · rw [Addition.Gidney.Measured.Reduction.Layout.modularWord_toffoliCount
        layout wide large modulus offset odd canonical zero]
  have coordinates := Addition.Gidney.Measured.Reduction.Layout.modularWord_coordinate_bounds
    layout wide large modulus offset
  have measured : Addition.Gidney.Measured.Instruction.wordMeasurementCount word ≤
      2 * (width - 2) := by
    rw [Addition.Gidney.Measured.Reduction.Layout.modularWord_measurementCount]
    split <;> omega
  have pool :=
    Addition.Gidney.Measured.Instruction.wordCircuit_pool_bound physical same output word path
  have duration := Addition.Gidney.Measured.Instruction.wordCircuit_quantumTime_bound
    physical same output word path
  constructor
  · rw [trace]
    exact (Capacity.capacity_quantum_pool_le (code.eventTrace path)).trans
      (pool.trans (Addition.Gidney.Measured.Instruction.coordinatePool_mono
        toffoli coordinates.1 coordinates.2 measured))
  · rw [depth]
    exact duration.trans (Nat.add_le_add (Nat.add_le_add toffoli coordinates.1) coordinates.2)

private lemma capacity_row_odd (layout : Measured.Layout encoding width) (selector : Fin width)
    (large : 3 ≤ width) (physical : QubitLayout encoding.width) (modulus : Nat)
    (strict : modulus < 2 ^ width) (odd : (BitVec.ofNat width modulus).getLsbD 0 = true)
    (offset : BitVec width) (canonical : offset.toNat < modulus)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat)
    (actual : Capacity.CapacityResources (Row.frame layout selector) physical modulus offset
      events time) :
    ResourcePool.ofList (Reduction.quantumEvents events) ≤
        oddRowPool (oracles := oracles) (services := services) width ∧ time ≤ oddRowTime width := by
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero => omega
      | succ width =>
          have notFull : modulus ≠ 2 ^ (width + 1 + 1) := Nat.ne_of_lt strict
          have selected : Scope.OriginalResources (layout.reductionLayout selector) (by omega)
              physical (BitVec.ofNat (width + 1 + 1) modulus) offset events time := by
            simpa only [Capacity.CapacityResources, Row.frame, ite_eq_right notFull] using actual
          apply original_strict_odd (layout.reductionLayout selector) (by omega) large
            physical (BitVec.ofNat _ modulus) offset odd _ events time selected
          simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt strict] using canonical

/-- The same original witnesses retain the strict odd-modulus resource bounds of the source MAC. -/
lemma mac_original_odd_bounds (layout : Measured.Layout encoding width)
    (large : 3 ≤ width) (physical : QubitLayout encoding.width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ width)
    (odd : (BitVec.ofNat width (store.read modulus).toNat).getLsbD 0 = true)
    (count : Nat) (bounded : count ≤ width)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat)
    (actual : OriginalResources layout physical coefficient modulus store count bounded
      events time) :
    ResourcePool.ofList (Reduction.quantumEvents events) ≤
        ResourcePool.scale count (oddRowPool (oracles := oracles) (services := services) width) ∧
      time ≤ count * oddRowTime width := by
  induction count generalizing events time with
  | zero =>
      obtain ⟨trace, duration⟩ := actual
      simp only [trace, duration, ResourcePool.ofList_nil, ResourcePool.scale_zero, Nat.zero_mul,
        le_refl, and_self]
  | succ count ih =>
      obtain ⟨first, last, firstTime, lastTime, trace, duration, firstActual, lastActual⟩ := actual
      have firstBound := ih (by omega) first firstTime firstActual
      have lastBound := capacity_row_odd layout ⟨count, by omega⟩ large physical
        (store.read modulus).toNat strict odd
        (Row.weightValue (oracles := oracles) (services := services)
          ⟨count, by omega⟩ coefficient modulus store)
        (Row.row_weightValue_lt (oracles := oracles) (services := services)
          ⟨count, by omega⟩ coefficient modulus store positive (Nat.le_of_lt strict))
        last lastTime lastActual
      constructor
      · rw [trace, Reduction.quantumEvents_append, ResourcePool.ofList_append,
          ResourcePool.scale_succ, add_comm]
        exact add_le_add lastBound.1 firstBound.1
      · rw [duration, Nat.succ_mul]
        exact Nat.add_le_add firstBound.2 lastBound.2

/-- The original odd-modulus budget is independent of the implementation and keeps native axes. -/
def OddBounds (width : Nat)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
      ResourcePool.scale width (oddRowPool (oracles := oracles) (services := services) width) ∧
    time ≤ width * oddRowTime width ∧
    Reduction.classicalOperations events ≤ width * (2 * width + 13)

/-- The actual full program retains the original odd quantum bounds and all paid classical work. -/
lemma mac_actual_odd_bounds (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (large : 3 ≤ width)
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
      dsimp only
      intro hidden outcome
      rcases mac_prefix_actual_original_resources layout physical sameWires coefficient modulus
        environment store (Nat.le_of_lt strict) (width + 1) le_rfl hidden outcome with zero | actual
      · exact Or.inl zero
      right
      have quantum := mac_original_odd_bounds layout large physical coefficient modulus store
        positive strict odd (width + 1) le_rfl _ _ actual
      exact ⟨quantum.1, quantum.2,
        mac_actual_classical physical sameWires layout coefficient modulus environment
          (store, hidden) outcome⟩

/-- Positive full output blocks derive their actual nonzero record and its original odd budget. -/
lemma mac_supported_block_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (large : 3 ≤ width)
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
  have bounded := mac_actual_odd_bounds physical sameWires layout large coefficient modulus
    environment original.1 valid.1 valid.2.1 valid.2.2 original.2.1 outcome
  have resources := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resources

/-- Actual AlgorithmRun support entails the strong original quantum bound and real classical cost.
-/
lemma mac_run_supports_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (large : 3 ≤ width)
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
  have bounded := mac_supported_block_odd physical sameWires layout large coefficient modulus
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded

/-- The complete program needs no extra space at zero width and reuses one row scope otherwise. -/
lemma mac_program_resident (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else 6 * width + 1)) + ctx.residentSpace := by
  cases width with
  | zero =>
      refine (Circuit.peakResidentSpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      exact mac_prefix_resident layout physical sameWires coefficient modulus _ le_rfl path

/-- Full-program auxiliary storage has the same real lexical lifetime as its resident row
scratch. -/
lemma mac_program_auxiliary (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else 6 * width + 1)) + ctx.auxiliarySpace := by
  cases width with
  | zero =>
      refine (Circuit.peakAuxiliarySpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      exact mac_prefix_auxiliary layout physical sameWires coefficient modulus _ le_rfl path

/-- Every syntactic prefix path retains a safe event envelope, including zero-operator choices. -/
lemma mac_prefix_allPath_count (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat)
    (bounded : count ≤ width)
    (path : (prefixProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus count bounded).Path) :
    ((prefixProgram layout physical sameWires coefficient modulus count bounded).eventTrace
      path).length ≤ count * (90 * width + 14) := by
  induction count with
  | zero => simp [prefixProgram, Circuit.eventTrace]
  | succ count ih =>
      change List.length (_ ++ _) ≤ _
      rw [List.length_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega) path.1)
        (Row.row_program_allPath_count layout ⟨count, by omega⟩ physical sameWires
          coefficient modulus path.2)

/-- Every syntactic prefix path has a separate quantum-duration envelope on the same real code. -/
lemma mac_prefix_allPath_quantumDepth (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat)
    (bounded : count ≤ width)
    (path : (prefixProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus count bounded).Path) :
    (prefixProgram layout physical sameWires coefficient modulus count bounded).depth
      Resource.Event.quantumDuration path ≤ count * (88 * width + 11) := by
  induction count with
  | zero => simp [prefixProgram, Circuit.depth, Circuit.eventDepth]
  | succ count ih =>
      change (prefixProgram layout physical sameWires coefficient modulus count (by omega)).depth
          Resource.Event.quantumDuration path.1 +
        (Row.program layout ⟨count, by omega⟩ physical sameWires coefficient modulus).depth
          Resource.Event.quantumDuration path.2 ≤ _
      rw [Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega) path.1)
        (Row.row_program_allPath_quantumDepth layout ⟨count, by omega⟩ physical sameWires
          coefficient modulus path.2)

/-- All full-program syntactic paths retain their event envelope across the entire original
domain. -/
lemma mac_program_allPath_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    ((program physical sameWires layout coefficient modulus).eventTrace path).length ≤
      width * (90 * width + 14) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact mac_prefix_allPath_count layout physical sameWires coefficient modulus _ le_rfl path

/-- The full all-path quantum envelope does not replace the stronger supported odd-modulus bound. -/
lemma mac_program_allPath_quantumDepth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).depth Resource.Event.quantumDuration
      path ≤ width * (88 * width + 11) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact mac_prefix_allPath_quantumDepth layout physical sameWires coefficient modulus
        _ le_rfl path

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC
