/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Arithmetic
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Size

/-!
# Actual resources of paid inverse preparation and clean multiplication

Every original producer phase and stored branch is charged. The producer
has zero quantum cost but paid classical instructions. Its scratch and Clean's
scratch have successive lifetimes; the two outer inverse/status cells remain
live throughout. All bounds use the actual chronological execution paths.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ClassicalRoutines.NumberTheory.XGCD.Native
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The original checked producer's persistent and active scratch remain separate lifetimes. -/
def producerSpace (width : Nat) : SpacePool .quantum :=
  ((Native.checkedInverseShapes width).map SpacePool.ofShape).sum +
    Native.checkedInverseActiveSpace .quantum width

/-- The two outer caller cells coexist with the larger actual child scratch peak. -/
def extraSpace (width : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.unsignedWord width) + SpacePool.ofShape .bit +
    SpacePool.max (producerSpace width) (SpacePool.ofShape (.bits (7 * width + 1)))

/-- Counting the same emitted native instructions also bounds their classical subset. -/
private lemma classical_le_length
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services))) :
    Reduction.classicalOperations events ≤ events.length := by
  induction events with
  | nil => rfl
  | cons event events inductionHypothesis =>
      have weight : Resource.Event.classicalOperationWeight event ≤ 1 := by
        cases event <;> simp [Resource.Event.classicalOperationWeight]
      simp only [Reduction.classicalOperations, List.map_cons, List.sum_cons, List.length_cons]
      unfold Reduction.classicalOperations at inductionHypothesis
      omega

/-- Every actual producer path pays at most the original native instruction envelope. -/
private lemma producer_count (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (Native.Shared.withCheckedInverse (model :=
      .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient modulus status inverse).Path) :
    ((Native.Shared.withCheckedInverse (model :=
      .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient modulus status inverse).eventTrace path).length ≤ 30 * width + 72 := by
  exact Native.Shared.withCheckedInverse_card_le
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      modulus coefficient status inverse path

/-- Real scope release preserves the exact producer and Clean chronological event records. -/
private lemma positive_trace
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let last := Clean.positiveActual (ctx := preparedCtx ctx (width + 1))
      layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
      (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1)) environment
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype last.1 := last.2.1
    ∀ original outcome,
    (positiveProgram layout physical sameWires coefficient modulus).eventTrace
      (chosen.2.2.record original outcome).2 =
    (Native.Shared.withCheckedInverse (model :=
      .quantum AlgorithmGate.model oracles BitWord.model services)
      (under coefficient (width + 1)) (under modulus (width + 1))
      (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))).eventTrace
      (produced coefficient modulus environment original).2 ++
    (Clean.positiveProgram (ctx := preparedCtx ctx (width + 1))
      layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
      (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))).eventTrace
      (last.2.2.record (produced coefficient modulus environment original).1 outcome.2).2 := by
  intros
  rfl

/-- Full producer syntax and both outer lexical scopes are charged at positive width. -/
lemma prepared_positive_size
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) :
    (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).size ≤
      2 * ((width + 1) * (MAC.rowSizeBound (width + 1) + 1) + 1) +
        6 * (width + 1) + 134 := by
  have last := Clean.clean_positive_size (ctx := preparedCtx ctx (width + 1))
    (oracles := oracles) (services := services)
    layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
    (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))
  change 1 + (1 + (1 + (Native.Shared.withCheckedInverse (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))).size +
      (Clean.positiveProgram (ctx := preparedCtx ctx (width + 1))
        layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
        (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))).size)) ≤ _
  rw [Native.Shared.withCheckedInverse_size]
  omega

/-- The same actual record charges both MACs and the paid inverse producer separately. -/
lemma prepared_positive_classical
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((positiveProgram layout physical sameWires coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      2 * (width + 1) * (2 * (width + 1) + 13) + 5 + (30 * (width + 1) + 72) := by
  dsimp only
  intro original outcome
  rw [positive_trace, Reduction.classicalOperations_append]
  have first := (classical_le_length _).trans (producer_count
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))
    (produced coefficient modulus environment original).2)
  have last := Clean.clean_positive_classical (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) environment
    (produced coefficient modulus environment original).1 outcome.2
  omega

/-- Every path retains Clean's independent quantum time; the paid classical producer has zero. -/
lemma prepared_positive_allPath_quantumDepth
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    (positiveProgram layout physical sameWires coefficient modulus).depth
      Resource.Event.quantumDuration path ≤
      2 * (width + 1) * (88 * (width + 1) + 11) + 3 * (width + 1) := by
  change (Native.Shared.withCheckedInverse (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))).depth
      Resource.Event.quantumDuration path.1 + _ ≤ _
  rw [Native.Shared.withCheckedInverse_depth_zero _ _ _ _ _ (fun _ => rfl), Nat.zero_add]
  exact Clean.clean_positive_allPath_quantumDepth (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) path.2

/-- The all-path instruction allowance includes every native inverse phase and both Clean arms. -/
lemma prepared_positive_allPath_count
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    ((positiveProgram layout physical sameWires coefficient modulus).eventTrace path).length ≤
      2 * (width + 1) * (90 * (width + 1) + 14) + 3 * (width + 1) + 5 +
        (30 * (width + 1) + 72) := by
  change List.length ((_ : List _) ++ _) ≤ _
  rw [List.length_append]
  have first := producer_count (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1)) path.1
  have last := Clean.clean_positive_allPath_count (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) path.2
  omega


/-- The existing producer scratch has its original classical widths and no quantum word. -/
lemma producerSpace_eq_bits : producerSpace width =
    SpacePool.ofShape (.bits (8 * (width + 1) + 9 * signedWidth width + 1)) := by
  funext axis
  cases axis <;> simp [producerSpace, Native.checkedInverseShapes,
    Native.checkedInverseActiveSpace, rawScratchSpace, stateShapes, activeScratchShapes,
    Native.checkedSelectionSpaceLimit,
    SignedReduction.Native.signedReductionSpaceLimit,
    SignedReduction.Native.signedReductionScratchSpace,
    SignedReduction.Native.signedReductionArithmeticSpace,
    SignedReduction.Native.negativeCorrectionScratchSpace,
    ClassicalRoutines.Modular.Reduce.Native.divisionShape,
    SpacePool.ofShape, SpacePool.max, CShape.bitWidth, signedWidth, xgcdWidth]
  simp only [Nat.max_def]
  split_ifs <;> omega


/-- The two children use a maximum of successive lifetimes, then add the outer word and status. -/
lemma extraSpace_eq_bits : extraSpace width =
    SpacePool.ofShape (.bits (9 * width + 9 * signedWidth width + 10)) := by
  rw [extraSpace, producerSpace_eq_bits]
  funext axis
  cases axis <;> simp [SpacePool.ofShape, SpacePool.max, CShape.bitWidth]; omega

/-- The actual sequential body peaks at the maximum of original producer and Clean scratch. -/
private lemma body_resident
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveBody (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    (positiveBody layout physical sameWires coefficient modulus).peakResidentSpace path ≤
      SpacePool.max (producerSpace (width + 1))
        (SpacePool.ofShape (.bits (7 * (width + 1) + 1))) +
          (preparedCtx ctx (width + 1)).residentSpace := by
  let first := Native.Shared.withCheckedInverse (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))
  let last := Clean.positiveProgram (oracles := oracles) (services := services)
    (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
    (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))
  refine (Circuit.peakResidentSpace_seq first last path).le.trans
    (SpacePool.max_le ?_ ?_)
  · exact (Native.Shared.withCheckedInverse_resident_le
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (under modulus (width + 1))
      (under coefficient (width + 1)) (statusCell ctx (width + 1))
      (inverseCell ctx (width + 1)) path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (Clean.clean_positive_resident (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
      (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
      (under modulus (width + 1)) path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Auxiliary ownership uses the same genuine successive scratch lifetimes. -/
private lemma body_auxiliary
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveBody (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    (positiveBody layout physical sameWires coefficient modulus).peakAuxiliarySpace path ≤
      SpacePool.max (producerSpace (width + 1))
        (SpacePool.ofShape (.bits (7 * (width + 1) + 1))) +
          (preparedCtx ctx (width + 1)).auxiliarySpace := by
  let first := Native.Shared.withCheckedInverse (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))
  let last := Clean.positiveProgram (oracles := oracles) (services := services)
    (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
    (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))
  refine (Circuit.peakAuxiliarySpace_seq first last path).le.trans
    (SpacePool.max_le ?_ ?_)
  · exact (Native.Shared.withCheckedInverse_auxiliary_le
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (under modulus (width + 1))
      (under coefficient (width + 1)) (statusCell ctx (width + 1))
      (inverseCell ctx (width + 1)) path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (Clean.clean_positive_auxiliary (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
      (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
      (under modulus (width + 1)) path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Both true outer scopes preserve the original bank and charge their simultaneous cells. -/
lemma prepared_positive_resident
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    (positiveProgram layout physical sameWires coefficient modulus).peakResidentSpace path ≤
      extraSpace (width + 1) + ctx.residentSpace := by
  let actualBody := positiveBody (oracles := oracles) (services := services)
    layout physical sameWires coefficient modulus
  let inner := Circuit.workspace (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (inverseCtx ctx (width + 1)) (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
    (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh actualBody
  have bodyBound := body_resident layout physical sameWires coefficient modulus path
  have innerEq := Circuit.peakResidentSpace_workspace
    (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
    (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh actualBody path
  have outerEq := Circuit.peakResidentSpace_workspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh inner path
  refine outerEq.le.trans (SpacePool.max_le ?_ (innerEq.le.trans (SpacePool.max_le ?_ ?_)))
  · intro axis
    exact Nat.le_add_left _ _
  · intro axis
    simp only [inverseCtx, Row.weightCtx, RuntimeCtx.residentSpace_addWorkspace,
      extraSpace, Pi.add_apply]
    omega
  · intro axis
    have bounded := bodyBound axis
    simp only [actualBody, preparedCtx, inverseCtx, Row.weightCtx,
      RuntimeCtx.residentSpace_addWorkspace,
      extraSpace, Pi.add_apply] at *
    omega

/-- Auxiliary peak retains the same original context and maximum active workspace. -/
lemma prepared_positive_auxiliary
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    (positiveProgram layout physical sameWires coefficient modulus).peakAuxiliarySpace path ≤
      extraSpace (width + 1) + ctx.auxiliarySpace := by
  let actualBody := positiveBody (oracles := oracles) (services := services)
    layout physical sameWires coefficient modulus
  let inner := Circuit.workspace (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (inverseCtx ctx (width + 1)) (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
    (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh actualBody
  have bodyBound := body_auxiliary layout physical sameWires coefficient modulus path
  have innerEq := Circuit.peakAuxiliarySpace_workspace
    (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
    (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh actualBody path
  have outerEq := Circuit.peakAuxiliarySpace_workspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh inner path
  refine outerEq.le.trans (SpacePool.max_le ?_ (innerEq.le.trans (SpacePool.max_le ?_ ?_)))
  · intro axis
    exact Nat.le_add_left _ _
  · intro axis
    simp only [inverseCtx, Row.weightCtx, RuntimeCtx.auxiliarySpace_addWorkspace,
      extraSpace, Pi.add_apply]
    omega
  · intro axis
    have bounded := bodyBound axis
    simp only [actualBody, preparedCtx, inverseCtx, Row.weightCtx,
      RuntimeCtx.auxiliarySpace_addWorkspace,
      extraSpace, Pi.add_apply] at *
    omega


/-- Unit weight on the exact quantum ledger, including measurements and preparation. -/
private def quantumWeight {model : ExecutionModel} : Resource.Event model → Nat
  | .classicalOperation _ | .classicalQuery _ => 0
  | _ => 1

/-- Filtering the actual quantum ledger counts precisely its own retained entries. -/
private lemma quantumEvents_length {model : ExecutionModel}
    (events : List (Resource.Event model)) :
    (Reduction.quantumEvents events).length = (events.map quantumWeight).sum := by
  induction events with
  | nil => rfl
  | cons event events inductionHypothesis =>
      cases event <;> simp_all [Reduction.quantumEvents, quantumWeight] <;> omega

/-- Every original inverse phase is classical, so no quantum ledger entry is dropped. -/
private lemma producer_quantumEvents (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (Native.Shared.withCheckedInverse (model :=
      .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient modulus status inverse).Path) :
    Reduction.quantumEvents ((Native.Shared.withCheckedInverse (model :=
      .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient modulus status inverse).eventTrace path) = [] := by
  apply List.length_eq_zero_iff.mp
  rw [quantumEvents_length]
  exact Native.Shared.withCheckedInverse_trace_weight_zero
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      modulus coefficient status inverse
    quantumWeight (fun _ => rfl) path

/-- The same actual path retains every Clean quantum coordinate and no producer quantum entry. -/
private lemma positive_quantumEvents
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    Reduction.quantumEvents ((positiveProgram layout physical sameWires
      coefficient modulus).eventTrace path) =
    Reduction.quantumEvents ((Clean.positiveProgram (ctx := preparedCtx ctx (width + 1))
      layout physical (prepared_wires physical sameWires)
      (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
      (under modulus (width + 1))).eventTrace path.2) := by
  change Reduction.quantumEvents (_ ++ _) = _
  rw [Reduction.quantumEvents_append, producer_quantumEvents, List.nil_append]

/-- Quantum time of the actual positive path is exactly that of its own Clean child. -/
private lemma positive_quantumDepth
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires coefficient modulus).Path) :
    (positiveProgram layout physical sameWires coefficient modulus).depth
      Resource.Event.quantumDuration path =
    (Clean.positiveProgram (ctx := preparedCtx ctx (width + 1))
      layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
      (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))).depth
        Resource.Event.quantumDuration path.2 := by
  change (Native.Shared.withCheckedInverse (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))).depth
      Resource.Event.quantumDuration path.1 + _ = _
  rw [Native.Shared.withCheckedInverse_depth_zero _ _ _ _ _ (fun _ => rfl), Nat.zero_add]
  rfl

/-- Strong supported odd bounds retain the same quantum pool and add the real inverse work. -/
def OddBounds (width : Nat)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
      Clean.oddPool (oracles := oracles) (services := services) width ∧
    time ≤ 2 * width * MAC.oddRowTime width + 3 * width ∧
    Reduction.classicalOperations events ≤
      2 * width * (2 * width + 13) + 5 + (30 * width + 72)

/-- One actual nonzero outcome inherits the original odd quantum targets from its Clean child. -/
lemma prepared_positive_odd_bounds
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (large : 5 ≤ width + 1)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let code := positiveProgram layout physical sameWires coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds (width + 1) (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have actual := Clean.clean_positive_odd_bounds (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires) large
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) environment
    (produced coefficient modulus environment (store, hidden)).1.1
    (by rw [produced_read]; exact positive) (by rw [produced_read]; exact strict)
    (by rw [produced_read]; exact odd)
    (produced coefficient modulus environment (store, hidden)).1.2 outcome.2
  rcases actual with zero | bounded
  · exact Or.inl ((prepared_positive_operator layout physical sameWires coefficient modulus
      environment (store, hidden) outcome).trans zero)
  · right
    refine ⟨?_, ?_, prepared_positive_classical layout physical sameWires coefficient modulus
      environment (store, hidden) outcome⟩
    · rw [positive_quantumEvents]
      exact bounded.1
    · rw [positive_quantumDepth]
      exact bounded.2.1

/-- Public-width dispatch retains the same supported odd record without a zero-width bank. -/
lemma prepared_actual_odd_bounds (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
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
      exact prepared_positive_odd_bounds layout physical sameWires large coefficient modulus
        environment store positive strict odd

/-- Actual positive output blocks retain their own original odd resource record. -/
lemma prepared_supported_block_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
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
  have bounded := prepared_actual_odd_bounds physical sameWires layout large coefficient
      modulus
    environment original.1 valid.1 valid.2.1 valid.2.2 original.2.1 outcome
  have resources := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resources

/-- Actual AlgorithmRun support entails the strong original quantum bound and real classical cost.
-/
lemma prepared_run_supports_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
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
  have bounded := prepared_supported_block_odd physical sameWires layout large coefficient
      modulus
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded

/-- Public width zero retains only its actual identity syntax. -/
lemma prepared_program_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).size ≤
        if width = 0 then 1 else
          2 * (width * (MAC.rowSizeBound width + 1) + 1) + 6 * width + 134 := by
  cases width with
  | zero => exact Nat.le_refl 1
  | succ width =>
      simpa only [program, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using
        prepared_positive_size (oracles := oracles) (services := services)
          layout physical sameWires coefficient modulus

/-- The exact dispatcher pays the actual two MACs and positive-capacity negative preparation. -/
lemma prepared_actual_classical (physical : QubitLayout encoding.width)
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
          2 * width * (2 * width + 13) +
            (if width = 0 then 0 else 5 + (30 * width + 72)) := by
  cases width with
  | zero => intros; exact Nat.le_refl 0
  | succ width =>
      simpa only [actual, program, Nat.add_assoc, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        prepared_positive_classical layout physical sameWires coefficient modulus environment

/-- The public capacity dispatcher allocates no quantum word and shares sequential classical
scopes. -/
lemma prepared_program_resident (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else
        9 * width + 9 * signedWidth width + 10)) + ctx.residentSpace := by
  cases width with
  | zero =>
      refine (Circuit.peakResidentSpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      simpa only [program, extraSpace_eq_bits, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        prepared_positive_resident layout physical sameWires coefficient modulus path

/-- The public capacity dispatcher allocates no quantum word and shares sequential classical
scopes. -/
lemma prepared_program_auxiliary (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else
        9 * width + 9 * signedWidth width + 10)) + ctx.auxiliarySpace := by
  cases width with
  | zero =>
      refine (Circuit.peakAuxiliarySpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      simpa only [program, extraSpace_eq_bits, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        prepared_positive_auxiliary layout physical sameWires coefficient modulus path


/-- The complete public-width program retains its independent quantum-time envelope. -/
lemma prepared_program_allPath_quantumDepth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    (program physical sameWires layout coefficient modulus).depth
      Resource.Event.quantumDuration path ≤ 2 * width * (88 * width + 11) + 3 * width := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact prepared_positive_allPath_quantumDepth layout physical sameWires
        coefficient modulus path

/-- Every public capacity charges all native and classical event leaves of its actual branch. -/
lemma prepared_program_allPath_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout coefficient modulus).Path) :
    ((program physical sameWires layout coefficient modulus).eventTrace path).length ≤
      2 * width * (90 * width + 14) + 3 * width +
        (if width = 0 then 0 else 5 + (30 * width + 72)) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      simpa only [actual, program, Nat.add_assoc, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        prepared_positive_allPath_count layout physical sameWires coefficient modulus path

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared
