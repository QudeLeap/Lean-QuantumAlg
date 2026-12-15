/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Arithmetic
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Resources.Coordinates
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Resources.Toffoli
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Resources
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-!
# Actual runtime clean-multiplication resources

Both measured MAC executions, five real classical preparation operations,
every native Fredkin row and every stored syntax node remain charged.
Sequential scopes share the existing physical bank and their live classical
storage peaks rather than accumulating across the two MAC calls.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean

noncomputable section

open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq


variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The original positive layout is retained with its declared MAC frame codomain. -/
private def measuredFrame (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width +
    1)) :
    MAC.Frame encoding (width + 1) := layout

/-- The typed frame is definitionally the same original physical layout data. -/
private lemma measuredFrame_eq
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1)) :
    (measuredFrame layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1)) =
      layout := rfl

/-- The actual unitary exchange has its unique typed execution path. -/
private def swapPath (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    (swap (oracles := oracles) (services := services) layout physical sameWires).Path := by
  change Unit
  exact ()

/-- The singleton native instruction word has its unique typed pair of paths. -/
private def nativePath (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    (Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires Fin.elim0
      [.native layout.swapWordGates]).Path := by
  change Unit × Unit
  exact ((), ())

/-- The actual unitary exchange retains exactly the original resident context. -/
private lemma swap_resident (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width
    + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (path : (swap (oracles := oracles) (services := services)
      layout physical sameWires).Path) :
    (swap (oracles := oracles) (services := services) layout physical
        sameWires).peakResidentSpace path = ctx.residentSpace := by
  exact Circuit.peakResidentSpace_unitary (native physical sameWires layout.swapWordGates) path

/-- The actual unitary exchange retains exactly the original auxiliary context. -/
private lemma swap_auxiliary (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (path : (swap (oracles := oracles) (services := services)
      layout physical sameWires).Path) :
    (swap (oracles := oracles) (services := services) layout physical
        sameWires).peakAuxiliarySpace path = ctx.auxiliarySpace := by
  exact Circuit.peakAuxiliarySpace_unitary (native physical sameWires layout.swapWordGates) path

/-- Each actual Fredkin row contributes its two CNOTs and one Toffoli. -/
lemma clean_swap_prefix_length (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (count : Nat) (bounded : count ≤ width + 1) :
    (layout.swapPrefixGates count bounded).length = 3 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [MAU.Multiplication.Gidney.Measured.Layout.swapPrefixGates,
        List.length_append, ih]
      change 3 * count + 3 = 3 * (count + 1)
      omega

/-- The literal native swap retains both list and same-wire embed nodes. -/
lemma clean_swap_size (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    (swap (oracles := oracles) (services := services) layout physical sameWires).size =
      6 * (width + 1) + 3 := by
  rw [swap, Circuit.circuit_unitary_size, native, unitaryOfEqualWires_size,
    GateSpec.gateSpec_programList_size,
    MAU.Multiplication.Gidney.Measured.Layout.swapWordGates, clean_swap_prefix_length]
  omega

/-- Both full MAC syntax trees, negative preparation, native swap and sequence nodes remain
charged. -/
lemma clean_positive_size (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) :
    (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient inverse modulus).size ≤
        2 * ((width + 1) * (MAC.rowSizeBound (width + 1) + 1) + 1) +
          6 * (width + 1) + 17 := by
  have first := MAC.mac_program_size (width := width + 1) (oracles := oracles) (services :=
      services)
    physical sameWires (measuredFrame layout) coefficient modulus
  have last := Negative.negative_program_size (width := width + 1) (oracles := oracles)
    (services := services) physical sameWires (measuredFrame layout) inverse modulus
  dsimp only [measuredFrame] at first last
  rw [positiveProgram, Circuit.circuit_seq_size, Circuit.circuit_seq_size, clean_swap_size]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at last
  omega

/-- The real controlled exchange contains no classical operation. -/
lemma clean_swap_classical (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (path : (swap (oracles := oracles) (services := services)
      layout physical sameWires).Path) :
    Reduction.classicalOperations ((swap (oracles := oracles) (services := services) layout
        physical sameWires).eventTrace path) = 0 :=
  Reduction.native_classicalOperations physical sameWires layout.swapWordGates

/-- Actual chronological event records retain the original Store and hidden state. -/
private lemma positive_record_trace (layout : MAU.Multiplication.Gidney.Measured.Layout
    encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    let first := MAC.actual (width := width + 1) physical sameWires environment
      (measuredFrame layout) coefficient modulus
    let last := Negative.actual (width := width + 1) physical sameWires environment
      (measuredFrame layout) inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype first.1 := first.2.1
    letI : Fintype last.1 := last.2.1
    ∀ original outcome,
    (positiveProgram layout physical sameWires coefficient inverse modulus).eventTrace
      (chosen.2.2.record original outcome).2 =
    (MAC.program (width := width + 1) physical sameWires
      (measuredFrame layout) coefficient modulus).eventTrace (first.2.2.record original
          outcome.1).2 ++
    ((swap (oracles := oracles) (services := services) layout physical sameWires).eventTrace
        (swapPath (oracles := oracles) (services := services) layout physical sameWires) ++
      (Negative.program (width := width + 1) physical sameWires
        (measuredFrame layout) inverse modulus).eventTrace
        (last.2.2.record original outcome.2.2).2) := by
  dsimp only
  intro original outcome
  let first := MAC.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  have restored : (first.2.2.record original outcome.1).1 = original :=
    MAC.mac_actual_state (width := width + 1) physical sameWires (measuredFrame layout)
      coefficient modulus environment original outcome.1
  change (MAC.program (width := width + 1) physical sameWires
      (measuredFrame layout) coefficient modulus).eventTrace (first.2.2.record original
          outcome.1).2 ++
    ((swap (oracles := oracles) (services := services) layout physical sameWires).eventTrace
        (swapPath (oracles := oracles) (services := services) layout physical sameWires) ++
      (Negative.program (width := width + 1) physical sameWires
        (measuredFrame layout) inverse modulus).eventTrace
        (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2.2).2) = _
  rw [restored]

/-- Actual serial quantum duration uses exactly the same chronological record paths. -/
private lemma positive_record_quantumDepth (layout : MAU.Multiplication.Gidney.Measured.Layout
    encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    let first := MAC.actual (width := width + 1) physical sameWires environment
      (measuredFrame layout) coefficient modulus
    let last := Negative.actual (width := width + 1) physical sameWires environment
      (measuredFrame layout) inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype first.1 := first.2.1
    letI : Fintype last.1 := last.2.1
    ∀ original outcome,
    (positiveProgram layout physical sameWires coefficient inverse modulus).depth
      Resource.Event.quantumDuration (chosen.2.2.record original outcome).2 =
    (MAC.program (width := width + 1) physical sameWires
      (measuredFrame layout) coefficient modulus).depth Resource.Event.quantumDuration
        (first.2.2.record original outcome.1).2 +
    ((swap (oracles := oracles) (services := services) layout physical sameWires).depth
        Resource.Event.quantumDuration
      (swapPath (oracles := oracles) (services := services) layout physical sameWires) +
      (Negative.program (width := width + 1) physical sameWires
        (measuredFrame layout) inverse modulus).depth Resource.Event.quantumDuration
        (last.2.2.record original outcome.2.2).2) := by
  dsimp only
  intro original outcome
  let first := MAC.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  have restored : (first.2.2.record original outcome.1).1 = original :=
    MAC.mac_actual_state (width := width + 1) physical sameWires (measuredFrame layout)
      coefficient modulus environment original outcome.1
  change (MAC.program (width := width + 1) physical sameWires
      (measuredFrame layout) coefficient modulus).depth Resource.Event.quantumDuration
      (first.2.2.record original outcome.1).2 +
    ((swap (oracles := oracles) (services := services) layout physical sameWires).depth
        Resource.Event.quantumDuration
      (swapPath (oracles := oracles) (services := services) layout physical sameWires) +
      (Negative.program (width := width + 1) physical sameWires
        (measuredFrame layout) inverse modulus).depth Resource.Event.quantumDuration
        (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2.2).2) = _
  rw [restored]

/-- The actual two MAC records pay their classical rows and the five negative-preparation writes. -/
lemma clean_positive_classical (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((positiveProgram layout physical sameWires coefficient inverse modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      2 * (width + 1) * (2 * (width + 1) + 13) + 5 := by
  dsimp only
  intro original outcome
  let first := MAC.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  rw [positive_record_trace layout physical sameWires coefficient inverse modulus environment,
    Reduction.classicalOperations_append, Reduction.classicalOperations_append,
    clean_swap_classical, Nat.zero_add]
  have firstBound := MAC.mac_actual_classical (width := width + 1) physical sameWires
    (measuredFrame layout) coefficient modulus environment original outcome.1
  have lastBound := Negative.negative_actual_classical (width := width + 1) physical sameWires
    (measuredFrame layout) inverse modulus environment original outcome.2.2
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at lastBound
  nlinarith

/-- Sequential execution shares the original quantum bank and peaks at its paid negative scope. -/
lemma clean_positive_resident (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient inverse modulus).Path) :
    (positiveProgram layout physical sameWires coefficient inverse modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (7 * (width + 1) + 1)) + ctx.residentSpace := by
  have first := MAC.mac_program_resident (width := width + 1) (oracles := oracles)
    (services := services) physical sameWires (measuredFrame layout) coefficient modulus path.1
  have last := Negative.negative_program_resident (width := width + 1) (oracles := oracles)
    (services := services) physical sameWires (measuredFrame layout) inverse modulus path.2.2
  dsimp only [measuredFrame] at first last
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · intro axis
    have bounded := first axis
    cases axis <;> simp only [SpacePool.ofShape, CShape.bitWidth, Pi.add_apply,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at * <;> omega
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · refine (swap_resident layout physical sameWires path.2.1).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
    · simpa only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using last

/-- Sequential execution shares the original quantum bank and peaks at its paid negative scope. -/
lemma clean_positive_auxiliary (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient inverse modulus).Path) :
    (positiveProgram layout physical sameWires coefficient inverse modulus).peakAuxiliarySpace
        path ≤
      SpacePool.ofShape (.bits (7 * (width + 1) + 1)) + ctx.auxiliarySpace := by
  have first := MAC.mac_program_auxiliary (width := width + 1) (oracles := oracles)
    (services := services) physical sameWires (measuredFrame layout) coefficient modulus path.1
  have last := Negative.negative_program_auxiliary (width := width + 1) (oracles := oracles)
    (services := services) physical sameWires (measuredFrame layout) inverse modulus path.2.2
  dsimp only [measuredFrame] at first last
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · intro axis
    have bounded := first axis
    cases axis <;> simp only [SpacePool.ofShape, CShape.bitWidth, Pi.add_apply,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at * <;> omega
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · refine (swap_auxiliary layout physical sameWires path.2.1).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
    · simpa only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using last

/-- Zero width stores one identity; positive capacities charge both full MAC trees and native
swap. -/
lemma clean_program_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient inverse modulus).size ≤
        if width = 0 then 1 else
          2 * (width * (MAC.rowSizeBound width + 1) + 1) + 6 * width + 17 := by
  cases width with
  | zero => exact Nat.le_refl 1
  | succ width =>
      simpa only [program, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using
        clean_positive_size (oracles := oracles) (services := services)
          layout physical sameWires coefficient inverse modulus

/-- The exact dispatcher pays the actual two MACs and positive-capacity negative preparation. -/
lemma clean_actual_classical (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((program physical sameWires layout coefficient inverse modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          2 * width * (2 * width + 13) + (if width = 0 then 0 else 5) := by
  cases width with
  | zero => intros; exact Nat.le_refl 0
  | succ width =>
      exact clean_positive_classical layout physical sameWires coefficient inverse
        modulus environment

/-- The public capacity dispatcher allocates no quantum word and shares sequential classical
scopes. -/
lemma clean_program_resident (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient inverse modulus).Path) :
    (program physical sameWires layout coefficient inverse modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else 7 * width + 1)) + ctx.residentSpace := by
  cases width with
  | zero =>
      refine (Circuit.peakResidentSpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      exact clean_positive_resident layout physical sameWires coefficient inverse modulus path

/-- The public capacity dispatcher allocates no quantum word and shares sequential classical
scopes. -/
lemma clean_program_auxiliary (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient inverse modulus).Path) :
    (program physical sameWires layout coefficient inverse modulus).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else 7 * width + 1)) + ctx.auxiliarySpace := by
  cases width with
  | zero =>
      refine (Circuit.peakAuxiliarySpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      exact clean_positive_auxiliary layout physical sameWires coefficient inverse modulus path

/-- The shared control makes the actual three native gates in each Fredkin row sequential. -/
lemma clean_swap_quantumDepth (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (path : (swap (oracles := oracles) (services := services)
      layout physical sameWires).Path) :
    (swap (oracles := oracles) (services := services) layout physical sameWires).depth
        Resource.Event.quantumDuration path =
      3 * (width + 1) := by
  change DepthExpr.depthEval Resource.Event.quantumDuration
    ((native physical sameWires layout.swapWordGates).eventDepth BitWord.model services) = _
  rw [native, unitaryOfEqualWires_depth,
    UnitaryCircuit.unitaryCircuit_quantumDuration_eq_unit_depth,
    UnitaryCircuit.unitaryCircuit_unit_depth_classical_context,
    GateSpec.programList_evaluatedEventDepth_unit,
    MAU.Multiplication.Gidney.Measured.Layout.swapWordGates, clean_swap_prefix_length]

/-- Every syntactic path pays both independent MAC envelopes and the actual serial Fredkin rows. -/
lemma clean_positive_allPath_quantumDepth
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient inverse modulus).Path) :
    (positiveProgram layout physical sameWires coefficient inverse modulus).depth
      Resource.Event.quantumDuration path ≤
        2 * (width + 1) * (88 * (width + 1) + 11) + 3 * (width + 1) := by
  have first := MAC.mac_program_allPath_quantumDepth (width := width + 1)
    (oracles := oracles) (services := services)
    physical sameWires (measuredFrame layout) coefficient modulus path.1
  have last := Negative.negative_program_allPath_quantumDepth (width := width + 1)
    (oracles := oracles) (services := services)
    physical sameWires (measuredFrame layout) inverse modulus path.2.2
  change (MAC.program (width := width + 1) physical sameWires (measuredFrame layout)
      coefficient modulus).depth
      Resource.Event.quantumDuration path.1 +
    ((swap (oracles := oracles) (services := services) layout physical sameWires).depth
        Resource.Event.quantumDuration path.2.1 +
      (Negative.program (width := width + 1) physical sameWires (measuredFrame layout) inverse
          modulus).depth
        Resource.Event.quantumDuration path.2.2) ≤ _
  rw [clean_swap_quantumDepth]
  nlinarith

/-- The literal original swap has only its width Toffolis and twice-width CNOTs. -/
lemma clean_swap_quantumPool (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (path : (swap (oracles := oracles) (services := services)
      layout physical sameWires).Path) :
    ResourcePool.ofList (Reduction.quantumEvents
      ((swap (oracles := oracles) (services := services) layout physical sameWires).eventTrace
          path)) ≤
      Instruction.coordinatePool oracles BitWord.model services (width + 1)
        (2 * (width + 1)) 0 0 := by
  change ResourcePool.ofList (Reduction.quantumEvents
    ((native physical sameWires layout.swapWordGates).eventTrace BitWord.model services)) ≤ _
  have coordinates := layout.swapPrefixGates_coordinates (width + 1) le_rfl
  have toffoli : (layout.swapWordGates.map GateSpec.toffoliMultiplicity).sum = width + 1 :=
    layout.swapPrefixGates_toffoli (width + 1) le_rfl
  have cnot : (layout.swapWordGates.map GateSpec.cnotMultiplicity).sum = 2 * (width + 1) :=
    coordinates.1
  have single : (layout.swapWordGates.map GateSpec.xMultiplicity).sum = 0 := coordinates.2
  have original := Instruction.wordCircuit_pool_bound (records := 0) (oracles := oracles)
    (operations := BitWord.model) (services := services)
    physical sameWires Fin.elim0 [.native layout.swapWordGates]
      (nativePath (oracles := oracles) (services := services) layout physical sameWires)
  change ResourcePool.ofList
    (((native physical sameWires layout.swapWordGates).eventTrace BitWord.model services) ++ []) ≤
      Instruction.coordinatePool oracles BitWord.model services
        (layout.swapWordGates.map GateSpec.toffoliMultiplicity).sum
        (layout.swapWordGates.map GateSpec.cnotMultiplicity).sum
        (layout.swapWordGates.map GateSpec.xMultiplicity).sum 0 at original
  rw [List.append_nil, toffoli, cnot, single] at original
  exact (Capacity.capacity_quantum_pool_le _).trans original

/-- The same original odd per-row pool is charged for both MACs and the actual native exchange. -/
def oddPool (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  ResourcePool.scale width (MAC.oddRowPool (oracles := oracles) (services := services) width) +
    (Instruction.coordinatePool oracles BitWord.model services width (2 * width) 0 0 +
      ResourcePool.scale width (MAC.oddRowPool (oracles := oracles) (services := services) width))

/-- Strong supported odd bounds retain quantum gates, measurements, duration and paid classical
work. -/
def OddBounds (width : Nat)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
      oddPool (oracles := oracles) (services := services) width ∧
    time ≤ 2 * width * MAC.oddRowTime width + 3 * width ∧
    Reduction.classicalOperations events ≤ 2 * width * (2 * width + 13) + 5

/-- These two witnesses refer to the literal child paths of one actual clean outcome. -/
private def OddChildren (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx) (hidden : services.HiddenState)
    (outcome : (positiveActual layout physical sameWires coefficient inverse modulus
      environment).1) : Prop :=
  let first := MAC.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) inverse modulus
  letI : Fintype first.1 := first.2.1
  letI : Fintype last.1 := last.2.1
  MAC.OddBounds (width + 1)
    ((MAC.program (width := width + 1) physical sameWires
      (measuredFrame layout) coefficient modulus).eventTrace
      (first.2.2.record (store, hidden) outcome.1).2)
    ((MAC.program (width := width + 1) physical sameWires
      (measuredFrame layout) coefficient modulus).depth Resource.Event.quantumDuration
      (first.2.2.record (store, hidden) outcome.1).2) ∧
  Negative.OddBounds (width + 1)
    ((Negative.program (width := width + 1) physical sameWires
      (measuredFrame layout) inverse modulus).eventTrace
      (last.2.2.record (store, hidden) outcome.2.2).2)
    ((Negative.program (width := width + 1) physical sameWires
      (measuredFrame layout) inverse modulus).depth Resource.Event.quantumDuration
      (last.2.2.record (store, hidden) outcome.2.2).2)

private lemma positive_actual_odd_children
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (large : 5 ≤ width + 1)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddChildren layout physical sameWires coefficient inverse modulus environment
        store hidden outcome := by
  dsimp only
  intro hidden outcome
  let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let first := MAC.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  have operatorEq := clean_positive_operator layout physical sameWires coefficient inverse
    modulus environment (store, hidden) outcome
  change (positiveActual layout physical sameWires coefficient inverse modulus
      environment).2.2.operator (store, hidden) outcome =
    (Negative.actual (width := width + 1) physical sameWires environment
      (measuredFrame layout) inverse modulus).2.2.operator (store, hidden) outcome.2.2 *
    ((native physical sameWires layout.swapWordGates).matrix environment.quantum :
      HilbertOperator ctx.register) *
    (MAC.actual (width := width + 1) physical sameWires environment
      (measuredFrame layout) coefficient modulus).2.2.operator
      (store, hidden) outcome.1 at operatorEq
  rcases MAC.mac_actual_odd_bounds (width := width + 1) physical sameWires (measuredFrame layout)
    (by omega) coefficient modulus environment store positive strict odd hidden outcome.1 with
      firstZero | firstBound
  · left; exact operatorEq.trans (by rw [firstZero, mul_zero])
  rcases Negative.negative_actual_odd_bounds (width := width + 1) physical sameWires
      (measuredFrame layout)
    (by omega) inverse modulus environment store positive strict odd hidden outcome.2.2 with
      lastZero | lastBound
  · left; exact operatorEq.trans (by rw [lastZero, zero_mul, zero_mul])
  right
  exact ⟨firstBound, lastBound⟩

/-- Independent pool/time algebra consumes the two proved children of that same actual record. -/
private lemma positive_odd_of_children (layout : MAU.Multiplication.Gidney.Measured.Layout
    encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx) (hidden : services.HiddenState)
    (outcome : (positiveActual layout physical sameWires coefficient inverse modulus
      environment).1)
    (children : OddChildren layout physical sameWires coefficient inverse modulus environment
      store hidden outcome) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    let code := positiveProgram layout physical sameWires coefficient inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    OddBounds (width + 1) (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
      (code.depth Resource.Event.quantumDuration
        (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  rcases children with ⟨firstBound, lastBound⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [positive_record_trace layout physical sameWires coefficient inverse modulus environment,
      Reduction.quantumEvents_append, Reduction.quantumEvents_append,
      ResourcePool.ofList_append, ResourcePool.ofList_append]
    exact add_le_add firstBound.1
      (add_le_add (clean_swap_quantumPool layout physical sameWires
        (swapPath (oracles := oracles) (services := services) layout physical sameWires))
          lastBound.1)
  · rw [positive_record_quantumDepth layout physical sameWires coefficient inverse modulus
      environment, clean_swap_quantumDepth]
    have firstTime := firstBound.2.1
    have lastTime := lastBound.2.1
    nlinarith
  · exact clean_positive_classical layout physical sameWires coefficient inverse modulus
      environment (store, hidden) outcome

/-- Every nonzero actual clean record retains both original odd MAC witnesses and the native
swap. -/
lemma clean_positive_odd_bounds
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (large : 5 ≤ width + 1)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    let code := positiveProgram layout physical sameWires coefficient inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds (width + 1) (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  rcases positive_actual_odd_children layout physical sameWires large coefficient inverse modulus
    environment store positive strict odd hidden outcome with zero | children
  · exact Or.inl zero
  · exact Or.inr (positive_odd_of_children layout physical sameWires coefficient inverse modulus
      environment store hidden outcome children)

/-- The actual same-record odd pool retains the original independent three closed gate targets. -/
lemma clean_oddPool_coordinates (large : 5 ≤ width) :
    ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .toffoli)
      (oddPool (oracles := oracles) (services := services) width) = 28 * width ^ 2 - 45 * width ∧
    ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .cnot)
      (oddPool (oracles := oracles) (services := services) width) = 108 * width ^ 2 - 178 * width ∧
    ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .singleQubit)
      (oddPool (oracles := oracles) (services := services) width) = 24 * width ^ 2 - 32 * width
          := by
  have toffoli := MAU.Multiplication.Gidney.Measured.Layout.multiplication_count_formula large
  have cnot := MAU.Multiplication.Gidney.Measured.Layout.multiplication_cnot_formula
    (width := width) (by omega)
  have single := MAU.Multiplication.Gidney.Measured.Layout.multiplication_single_formula
    (width := width) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa [oddPool, MAC.oddRowPool, Instruction.coordinatePool, Nat.add_assoc] using toffoli
  · simpa [oddPool, MAC.oddRowPool, Instruction.coordinatePool, Nat.add_assoc] using cnot
  · simpa [oddPool, MAC.oddRowPool, Instruction.coordinatePool, Nat.add_assoc] using single

lemma clean_actual_odd_bounds (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
    (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ width)
    (odd : (BitVec.ofNat width (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := actual physical sameWires environment layout coefficient inverse modulus
    let code := program physical sameWires layout coefficient inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds width (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  cases width with
  | zero => omega
  | succ width =>
      exact clean_positive_odd_bounds layout physical sameWires large coefficient inverse modulus
        environment store positive strict odd

/-- Positive full output blocks derive their actual nonzero record and its original odd budget. -/
lemma clean_supported_block_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
    (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (domain : ∀ original, 0 < (state.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true)
    (result : Store ctx × (services.HiddenState × (History ×
      (program (oracles := oracles) (services := services)
        physical sameWires layout coefficient inverse modulus).Path)))
    (positive : 0 < (((program physical sameWires layout coefficient inverse modulus).execute
      environment Reference state).block result).mass) :
    OddBounds width
      ((program physical sameWires layout coefficient inverse modulus).eventTrace result.2.2.2)
      ((program physical sameWires layout coefficient inverse modulus).depth
        Resource.Event.quantumDuration result.2.2.2) := by
  let chosen := actual physical sameWires environment layout coefficient inverse modulus
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference state result positive
  have valid := domain original inputPositive
  have bounded := clean_actual_odd_bounds physical sameWires layout large coefficient inverse
      modulus
    environment original.1 valid.1 valid.2.1 valid.2.2 original.2.1 outcome
  have resources := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resources

/-- Actual AlgorithmRun support entails the strong original quantum bound and real classical cost.
-/
lemma clean_run_supports_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
    (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    {shape : CShape} (output : Output ctx shape)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register)
    (input : ExecutionState (Store ctx × services.HiddenState) (ctx.register.prod Reference))
    (domain : ∀ original, 0 < (input.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true) :
    let run : AlgorithmRun (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx shape := ⟨program physical sameWires layout coefficient inverse modulus, output⟩
    ∀ path, run.Supports environment Reference input path →
      OddBounds width (run.code.eventTrace path)
        (run.code.depth Resource.Event.quantumDuration path) := by
  classical
  dsimp only
  intro path supported
  let initial := input.mapClassical (fun value => (value.1, (value.2, value.1)))
  let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
    program physical sameWires layout coefficient inverse modulus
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
  have bounded := clean_supported_block_odd physical sameWires layout large coefficient inverse
      modulus
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded


private lemma native_list_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) :
    ((native (oracles := oracles) physical sameWires gates).eventTrace
      BitWord.model services).length = gates.length := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
      change List.length ((gate.program physical oracles).eventTrace BitWord.model services ++
        (native physical sameWires rest).eventTrace BitWord.model services) = _
      rw [List.length_append, ih]
      have head : ((gate.program physical oracles).eventTrace BitWord.model services).length =
          1 := by
        cases gate <;> rfl
      rw [head]
      simp only [List.length_cons]
      omega

/-- The real swap emits exactly three native events per original paired word bit. -/
lemma clean_swap_count (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (path : (swap (oracles := oracles) (services := services)
      layout physical sameWires).Path) :
    ((swap (oracles := oracles) (services := services) layout physical sameWires).eventTrace
        path).length = 3 * (width + 1) := by
  change ((native physical sameWires layout.swapWordGates).eventTrace
    BitWord.model services).length = _
  rw [native_list_count, MAU.Multiplication.Gidney.Measured.Layout.swapWordGates,
    clean_swap_prefix_length]

/-- The full stored branch tree has an independent all-path event envelope. -/
lemma clean_positive_allPath_count
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient inverse modulus).Path) :
    ((positiveProgram layout physical sameWires coefficient inverse modulus).eventTrace
      path).length ≤ 2 * (width + 1) * (90 * (width + 1) + 14) + 3 * (width + 1) + 5 := by
  have first := MAC.mac_program_allPath_count (width := width + 1)
    (oracles := oracles) (services := services)
    physical sameWires (measuredFrame layout) coefficient modulus path.1
  have last := Negative.negative_program_allPath_count (width := width + 1)
    (oracles := oracles) (services := services)
    physical sameWires (measuredFrame layout) inverse modulus path.2.2
  change List.length ((MAC.program (width := width + 1) physical sameWires (measuredFrame
      layout) coefficient
      modulus).eventTrace
      path.1 ++ ((swap (oracles := oracles) (services := services) layout physical
          sameWires).eventTrace path.2.1 ++
        (Negative.program (width := width + 1) physical sameWires (measuredFrame layout) inverse
            modulus).eventTrace path.2.2)) ≤ _
  rw [List.length_append, List.length_append, clean_swap_count]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at last
  nlinarith

/-- The real identity case and positive-capacity program retain their independent time envelope. -/
lemma clean_program_allPath_quantumDepth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient inverse modulus).Path) :
    (program physical sameWires layout coefficient inverse modulus).depth
      Resource.Event.quantumDuration path ≤ 2 * width * (88 * width + 11) + 3 * width := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact clean_positive_allPath_quantumDepth layout physical sameWires
        coefficient inverse modulus path

/-- Every public capacity charges all native and classical event leaves of its actual branch. -/
lemma clean_program_allPath_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient inverse modulus).Path) :
    ((program physical sameWires layout coefficient inverse modulus).eventTrace path).length ≤
      2 * width * (90 * width + 14) + 3 * width + (if width = 0 then 0 else 5) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact clean_positive_allPath_count layout physical sameWires coefficient inverse modulus path

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean
