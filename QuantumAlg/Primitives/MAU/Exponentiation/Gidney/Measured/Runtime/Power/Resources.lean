/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Arithmetic
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.Modular.NativePower.Multiply.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Resources

/-!
# Actual paid selected-power resources

The real copy and every public-position square are paid native operations.
The stored iteration body is counted even for zero repetitions. The same
measured multiplication retains its quantum bank, ledger and time; successive
square and inverse/multiplication scratch lifetimes take a maximum.
-/

namespace QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
noncomputable section
open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
attribute [local instance] Classical.decEq
variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The one current-power word remains live beside the larger original child scratch. -/
def extraSpace (width : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.unsignedWord width) + Prepared.extraSpace width

/-- The original square stores its actual two scopes and three native instructions. -/
lemma square_size (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (square (oracles := oracles) (services := services) current modulus).size = 7 :=
  NativePower.Runtime.scopedMultiply_size (model := Model oracles services)
    (NativePower.wordRead current) (NativePower.wordRead current) modulus current

/-- Even an empty iterate stores the full actual square body. -/
lemma preparation_size (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat) :
    (preparation (oracles := oracles) (services := services) base modulus current index).size =
      10 := by
  change 1 + 1 + (1 + (square (oracles := oracles) (services := services)
    current modulus).size) = _
  rw [square_size]

/-- The actual square emits the same three native operations on every path. -/
private lemma square_trace (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (square (oracles := oracles) (services := services) current modulus).Path) :
    (square (oracles := oracles) (services := services) current modulus).eventTrace path =
      NativePower.multiplyEvents
      (Model oracles services) width :=
  NativePower.nativePower_scopedMultiply_eventTrace (model := Model oracles services)
    (NativePower.wordRead current) (NativePower.wordRead current) modulus current path

/-- The original copy and ordered square iterations remain in the exact emitted ledger. -/
private lemma preparation_trace (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    (preparation (oracles := oracles) (services := services) base modulus current
      index).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := Model oracles services)
        (.wordUnary .copy width))] ++
      (List.replicate index (NativePower.multiplyEvents (Model oracles services) width)).flatten :=
      by
  change (BitWord.instruction (execution := Model oracles services)
    (loadOp base current)).eventTrace path.1 ++
    (List.ofFn (fun position : Fin index =>
      (square (oracles := oracles) (services := services) current modulus).eventTrace (path.2
      position))).flatten = _
  rw [BitWord.bitWord_instruction_eventTrace]
  simp only [square_trace, List.ofFn_const]
  rfl

/-- Every original copy and square instruction is counted on its actual path. -/
lemma preparation_count (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    ((preparation (oracles := oracles) (services := services) base modulus current
      index).eventTrace path).length = 1 + 3 * index := by
  rw [preparation_trace]
  simp [List.length_flatten, NativePower.multiplyEvents, Nat.mul_comm, Nat.add_comm]

/-- Every precomputation event is an actual native classical operation. -/
lemma preparation_classical (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    Reduction.classicalOperations ((preparation (oracles := oracles) (services := services) base
      modulus current index).eventTrace path) =
      1 + 3 * index := by
  rw [preparation_trace]
  simp [Reduction.classicalOperations, NativePower.multiplyEvents,
    Resource.Event.classicalOperationWeight, Nat.mul_comm]

/-- All actual precomputation phases retain zero quantum-only duration. -/
private lemma square_quantumDepth (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (square (oracles := oracles) (services := services) current modulus).Path) :
    (square (oracles := oracles) (services := services) current modulus).depth
      Resource.Event.quantumDuration path = 0 := by
  change (NativePower.scopedMultiply (model := Model oracles services)
    (NativePower.wordRead current) (NativePower.wordRead current) modulus current).depth
      Resource.Event.quantumDuration path = 0
  have actual := NativePower.nativePower_scopedMultiply_durationDepth
    (model := Model oracles services) (NativePower.wordRead current)
    (NativePower.wordRead current) modulus current Resource.Event.quantumDuration path
  exact actual.trans (by simp [NativePower.multiplyEvents])

/-- The public repetition count changes actual classical work without quantum time. -/
lemma preparation_quantumDepth (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    (preparation (oracles := oracles) (services := services) base modulus current index).depth
      Resource.Event.quantumDuration path = 0 := by
  change (BitWord.instruction (execution := Model oracles services) (loadOp base current)).depth
    Resource.Event.quantumDuration path.1 +
    DepthExpr.depthEval Resource.Event.quantumDuration
      (.indexedProduct "circuit-iteration" index .id
        (fun position => (square (oracles := oracles) (services := services) current
      modulus).eventDepth (path.2 position))) = 0
  rw [BitWord.bitWord_instruction_depth]
  simp only [Resource.Event.quantumDuration_classicalOperation,
    DepthExpr.depthEval_indexedProduct, DepthExpr.depthEval_id, Nat.zero_add]
  exact Finset.sum_eq_zero (fun position _ => square_quantumDepth current modulus (path.2 position))

/-- The real prefix return and original measured record share one chronological ledger. -/
private lemma positive_trace
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    let last := Prepared.positiveActual (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1))
      layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1)) environment
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype last.1 := last.2.1
    ∀ original outcome,
    (positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index).eventTrace
      (chosen.2.2.record original outcome).2 =
    (preparation (oracles := oracles) (services := services) (Row.underWeight base (width + 1))
      (Row.underWeight modulus (width + 1))
      (Row.weightCell ctx (width + 1)) index).eventTrace
      (enteredResult (oracles := oracles) (services := services) base modulus index original).2 ++
    (Prepared.positiveProgram (ctx := Row.weightCtx ctx (width + 1))
      layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1))).eventTrace
      (last.2.2.record (enteredResult (oracles := oracles) (services := services) base modulus
      index original).1 outcome.2).2 := by
  intros
  rfl

/-- The same actual record pays all real squares and the complete checked inverse producer. -/
lemma power_positive_classical
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((positiveProgram (oracles := oracles) (services := services) layout physical sameWires
      base modulus index).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      2 * (width + 1) * (2 * (width + 1) + 13) + 5 +
        (30 * (width + 1) + 72) + (1 + 3 * index) := by
  dsimp only
  intro original outcome
  rw [positive_trace, Reduction.classicalOperations_append]
  have first := preparation_classical (oracles := oracles) (services := services)
    (Row.underWeight base (width + 1)) (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index
    (enteredResult (oracles := oracles) (services := services) base modulus index original).2
  have child := Prepared.prepared_positive_classical (ctx := Row.weightCtx ctx (width + 1))
    layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1
      outcome.2
  omega

/-- The copied current word, stored loop body and paid-inverse multiplication are all charged. -/
lemma power_positive_size
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat) :
    (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).size ≤
      2 * ((width + 1) * (MAC.rowSizeBound (width + 1) + 1) + 1) +
        6 * (width + 1) + 146 := by
  have child := Prepared.prepared_positive_size (ctx := Row.weightCtx ctx (width + 1))
    (oracles := oracles) (services := services) layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1))) (Row.underWeight modulus (width + 1))
  change 1 + (1 + (preparation (oracles := oracles) (services := services) (Row.underWeight base
      (width + 1))
    (Row.underWeight modulus (width + 1)) (Row.weightCell ctx (width + 1)) index).size +
    (Prepared.positiveProgram (ctx := Row.weightCtx ctx (width + 1))
      layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1))).size) ≤ _
  rw [preparation_size]
  omega

/-- All paths retain exactly the original child quantum-time allowance. -/
lemma power_positive_allPath_quantumDepth
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    (positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index).depth
      Resource.Event.quantumDuration path ≤
      2 * (width + 1) * (88 * (width + 1) + 11) + 3 * (width + 1) := by
  change (preparation (oracles := oracles) (services := services) (Row.underWeight base (width +
      1)) (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index).depth Resource.Event.quantumDuration path.1 + _ ≤ _
  rw [preparation_quantumDepth, Nat.zero_add]
  exact Prepared.prepared_positive_allPath_quantumDepth
    (ctx := Row.weightCtx ctx (width + 1)) layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) path.2

/-- All actual event leaves include every public-position square and real copy. -/
lemma power_positive_allPath_count
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    ((positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index).eventTrace path).length ≤
      2 * (width + 1) * (90 * (width + 1) + 14) + 3 * (width + 1) + 5 +
        (30 * (width + 1) + 72) + (1 + 3 * index) := by
  change List.length ((_ : List _) ++ _) ≤ _
  rw [List.length_append, preparation_count]
  have child := Prepared.prepared_positive_allPath_count
    (ctx := Row.weightCtx ctx (width + 1)) layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) path.2
  omega

/-- The current word and accepted child scratch are the exact advertised extra bits. -/
lemma extraSpace_eq_bits : extraSpace width =
    SpacePool.ofShape (.bits (10 * width + 9 *
      ClassicalRoutines.NumberTheory.Checked.SignedReduction.signedWidth width + 10)) := by
  rw [extraSpace, Prepared.extraSpace_eq_bits]
  funext axis
  cases axis <;> simp [SpacePool.ofShape, CShape.bitWidth]; omega

/-- The original square scratch fits within the larger accepted inverse lifetime. -/
private lemma squareSpace_le : NativePower.additionalSpace .quantum width ≤
    Prepared.extraSpace width := by
  rw [Prepared.extraSpace_eq_bits]
  intro axis
  cases axis <;> simp [NativePower.additionalSpace, SpacePool.ofShape, CShape.bitWidth]; omega

/-- The actual finite square loop uses the original simultaneous native scratch cells. -/
private lemma loop_resident (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (path : (Circuit.iterate index
      (square (oracles := oracles) (services := services) current modulus)).Path) :
    (Circuit.iterate index (square (oracles := oracles) (services := services) current
      modulus)).peakResidentSpace path ≤
      Prepared.extraSpace width + ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  change visited ∈ ctx :: (List.ofFn (fun position : Fin index =>
    (square (oracles := oracles) (services := services) current modulus).visitedContexts (path
      position))).flatten at present
  rcases List.mem_cons.mp present with same | present
  · subst visited
    intro axis
    exact Nat.le_add_left _ _
  · rcases List.mem_flatten.mp present with ⟨contexts, contextsPresent, visitedPresent⟩
    rcases List.mem_ofFn.mp contextsPresent with ⟨position, same⟩
    subst contexts
    have native := NativePower.nativePower_scopedMultiply_resident
      (model := Model oracles services) (NativePower.wordRead current)
      (NativePower.wordRead current) modulus current (path position)
    exact ((square (oracles := oracles) (services := services) current
      modulus).residentSpace_le_peak_of_visited (path position) visited visitedPresent).trans
        (native.le.trans (add_le_add squareSpace_le le_rfl))

/-- The real copy and square loop reuse their scratch before the measured child begins. -/
private lemma preparation_resident (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    (preparation (oracles := oracles) (services := services) base modulus current
      index).peakResidentSpace path ≤
      Prepared.extraSpace width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq
    (BitWord.instruction (execution := Model oracles services) (loadOp base current))
    (Circuit.iterate index (square (oracles := oracles) (services := services) current modulus))
      path).le.trans (SpacePool.max_le ?_ ?_)
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visited present
    have same : visited = ctx := List.mem_singleton.mp present
    subst visited
    intro axis
    exact Nat.le_add_left _ _
  · exact loop_resident current modulus index path.2

/-- Successive prefix and measured lifetimes retain their actual maximum on the same bank. -/
private lemma body_resident
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (body (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    (body layout physical sameWires base modulus index).peakResidentSpace path ≤
      Prepared.extraSpace (width + 1) + (Row.weightCtx ctx (width + 1)).residentSpace := by
  let first := preparation (oracles := oracles) (services := services)
    (Row.underWeight base (width + 1)) (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index
  let last := Prepared.positiveProgram (oracles := oracles) (services := services)
    (ctx := Row.weightCtx ctx (width + 1)) layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1))
  exact (Circuit.peakResidentSpace_seq first last path).le.trans (SpacePool.max_le
    (preparation_resident _ _ _ index path.1)
    (Prepared.prepared_positive_resident layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1)) path.2))

/-- The real outer current word coexists with the larger sequential child scratch peak. -/
lemma power_positive_resident
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    (positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index).peakResidentSpace path ≤
      extraSpace (width + 1) + ctx.residentSpace := by
  let actualBody := body (oracles := oracles) (services := services)
    layout physical sameWires base modulus index
  have bounded := body_resident layout physical sameWires base modulus index path
  have outer := Circuit.peakResidentSpace_workspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh actualBody path
  refine outer.le.trans (SpacePool.max_le ?_ ?_)
  · intro axis
    exact Nat.le_add_left _ _
  · intro axis
    have bound := bounded axis
    simp only [actualBody, extraSpace, Row.weightCtx, RuntimeCtx.residentSpace_addWorkspace,
      Pi.add_apply] at *
    omega

/-- The actual finite square loop uses the original simultaneous native scratch cells. -/
private lemma loop_auxiliary (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (path : (Circuit.iterate index
      (square (oracles := oracles) (services := services) current modulus)).Path) :
    (Circuit.iterate index (square (oracles := oracles) (services := services) current
      modulus)).peakAuxiliarySpace path ≤
      Prepared.extraSpace width + ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  change visited ∈ ctx :: (List.ofFn (fun position : Fin index =>
    (square (oracles := oracles) (services := services) current modulus).visitedContexts (path
      position))).flatten at present
  rcases List.mem_cons.mp present with same | present
  · subst visited
    intro axis
    exact Nat.le_add_left _ _
  · rcases List.mem_flatten.mp present with ⟨contexts, contextsPresent, visitedPresent⟩
    rcases List.mem_ofFn.mp contextsPresent with ⟨position, same⟩
    subst contexts
    have native := NativePower.nativePower_scopedMultiply_auxiliary
      (model := Model oracles services) (NativePower.wordRead current)
      (NativePower.wordRead current) modulus current (path position)
    exact ((square (oracles := oracles) (services := services) current
      modulus).auxiliarySpace_le_peak_of_visited (path position) visited visitedPresent).trans
        (native.le.trans (add_le_add squareSpace_le le_rfl))

/-- The real copy and square loop reuse their scratch before the measured child begins. -/
private lemma preparation_auxiliary (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    (preparation (oracles := oracles) (services := services) base modulus current
      index).peakAuxiliarySpace path ≤
      Prepared.extraSpace width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq
    (BitWord.instruction (execution := Model oracles services) (loadOp base current))
    (Circuit.iterate index (square (oracles := oracles) (services := services) current modulus))
      path).le.trans (SpacePool.max_le ?_ ?_)
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro visited present
    have same : visited = ctx := List.mem_singleton.mp present
    subst visited
    intro axis
    exact Nat.le_add_left _ _
  · exact loop_auxiliary current modulus index path.2

/-- Successive prefix and measured lifetimes retain their actual maximum on the same bank. -/
private lemma body_auxiliary
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (body (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    (body layout physical sameWires base modulus index).peakAuxiliarySpace path ≤
      Prepared.extraSpace (width + 1) + (Row.weightCtx ctx (width + 1)).auxiliarySpace := by
  let first := preparation (oracles := oracles) (services := services)
    (Row.underWeight base (width + 1)) (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index
  let last := Prepared.positiveProgram (oracles := oracles) (services := services)
    (ctx := Row.weightCtx ctx (width + 1)) layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1))
  exact (Circuit.peakAuxiliarySpace_seq first last path).le.trans (SpacePool.max_le
    (preparation_auxiliary _ _ _ index path.1)
    (Prepared.prepared_positive_auxiliary layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1)) path.2))

/-- The real outer current word coexists with the larger sequential child scratch peak. -/
lemma power_positive_auxiliary
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    (positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index).peakAuxiliarySpace path ≤
      extraSpace (width + 1) + ctx.auxiliarySpace := by
  let actualBody := body (oracles := oracles) (services := services)
    layout physical sameWires base modulus index
  have bounded := body_auxiliary layout physical sameWires base modulus index path
  have outer := Circuit.peakAuxiliarySpace_workspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh actualBody path
  refine outer.le.trans (SpacePool.max_le ?_ ?_)
  · intro axis
    exact Nat.le_add_left _ _
  · intro axis
    have bound := bounded axis
    simp only [actualBody, extraSpace, Row.weightCtx, RuntimeCtx.auxiliarySpace_addWorkspace,
      Pi.add_apply] at *
    omega

/-- No classical copy or square removes any preparation or measurement quantum event. -/
private lemma preparation_quantumEvents (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    Reduction.quantumEvents ((preparation (oracles := oracles) (services := services) base
      modulus current index).eventTrace path) = [] := by
  rw [preparation_trace]
  simp only [Reduction.quantumEvents_append]
  have squares : Reduction.quantumEvents
      (List.replicate index (NativePower.multiplyEvents (Model oracles services) width)).flatten =
      [] := by
    induction index with
    | zero => rfl
    | succ index _ =>
        simp [List.replicate_succ, List.flatten_cons,
          NativePower.multiplyEvents, Reduction.quantumEvents]
  rw [squares]
  rfl

/-- The actual path retains the exact quantum ledger of its own original measured child. -/
private lemma positive_quantumEvents
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    Reduction.quantumEvents ((positiveProgram (oracles := oracles) (services := services) layout
      physical sameWires
      base modulus index).eventTrace path) =
    Reduction.quantumEvents ((Prepared.positiveProgram (ctx := Row.weightCtx ctx (width + 1))
      layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1))).eventTrace path.2) := by
  change Reduction.quantumEvents (_ ++ _) = _
  rw [Reduction.quantumEvents_append, preparation_quantumEvents, List.nil_append]

/-- Every actual precomputation phase leaves the original child's quantum duration unchanged. -/
private lemma positive_quantumDepth
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (path : (positiveProgram (oracles := oracles) (services := services)
      layout physical sameWires base modulus index).Path) :
    (positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index).depth
      Resource.Event.quantumDuration path =
    (Prepared.positiveProgram (ctx := Row.weightCtx ctx (width + 1))
      layout physical (scope_wires physical sameWires)
      (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1))).depth Resource.Event.quantumDuration path.2 := by
  change (preparation (oracles := oracles) (services := services) (Row.underWeight base (width +
      1)) (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index).depth Resource.Event.quantumDuration path.1 + _ = _
  rw [preparation_quantumDepth, Nat.zero_add]
  rfl

/-- Strong original quantum coordinates include all real selected-power classical work. -/
def OddBounds (width index : Nat)
    (events : List (Resource.Event (Model oracles services))) (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
      Clean.oddPool (oracles := oracles) (services := services) width ∧
    time ≤ 2 * width * MAC.oddRowTime width + 3 * width ∧
    Reduction.classicalOperations events ≤
      2 * width * (2 * width + 13) + 5 + (30 * width + 72) + (1 + 3 * index)

/-- The same nonzero actual outcome inherits every original supported odd quantum coordinate. -/
lemma power_positive_odd_bounds
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (large : 5 ≤ width + 1)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    let code := positiveProgram (oracles := oracles) (services := services) layout physical
      sameWires base modulus index
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds (width + 1) index (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have actual := Prepared.prepared_positive_odd_bounds (ctx := Row.weightCtx ctx (width + 1))
    layout physical (scope_wires physical sameWires) large
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index (store,
      hidden)).1.1
    (by rw [enteredResult_read]; exact positive) (by rw [enteredResult_read]; exact strict)
    (by rw [enteredResult_read]; exact odd)
    (enteredResult (oracles := oracles) (services := services) base modulus index (store,
      hidden)).1.2 outcome.2
  rcases actual with zero | bounded
  · exact Or.inl ((power_operator layout physical sameWires base modulus index environment
      (store, hidden) outcome).trans zero)
  · right
    refine ⟨?_, ?_, power_positive_classical layout physical sameWires base modulus index
      environment (store, hidden) outcome⟩
    · rw [positive_quantumEvents]
      exact bounded.1
    · rw [positive_quantumDepth]
      exact bounded.2.1

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_actual_odd_bounds (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
    (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ width)
    (odd : (BitVec.ofNat width (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := actual physical sameWires index environment layout base modulus
    let code := program physical sameWires index layout base modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds width index (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  cases width with
  | zero => omega
  | succ width =>
      exact power_positive_odd_bounds layout physical sameWires large base modulus index
        environment store positive strict odd

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_supported_block_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
    (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (domain : ∀ original, 0 < (state.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true)
    (result : Store ctx × (services.HiddenState × (History ×
      (program (oracles := oracles) (services := services)
        physical sameWires index layout base modulus).Path)))
    (positive : 0 < (((program physical sameWires index layout base modulus).execute
      environment Reference state).block result).mass) :
    OddBounds width index
      ((program physical sameWires index layout base modulus).eventTrace result.2.2.2)
      ((program physical sameWires index layout base modulus).depth
        Resource.Event.quantumDuration result.2.2.2) := by
  let chosen := actual physical sameWires index environment layout base modulus
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference state result positive
  have valid := domain original inputPositive
  have bounded := power_actual_odd_bounds physical sameWires layout large base
      modulus index
    environment original.1 valid.1 valid.2.1 valid.2.2 original.2.1 outcome
  have resources := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resources

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_run_supports_odd (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (large : 5 ≤ width)
    (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    {shape : CShape} (output : Output ctx shape)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register)
    (input : ExecutionState (Store ctx × services.HiddenState) (ctx.register.prod Reference))
    (domain : ∀ original, 0 < (input.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true) :
    let run : AlgorithmRun (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx shape := ⟨program physical sameWires index layout base modulus, output⟩
    ∀ path, run.Supports environment Reference input path →
      OddBounds width index (run.code.eventTrace path)
        (run.code.depth Resource.Event.quantumDuration path) := by
  classical
  dsimp only
  intro path supported
  let initial := input.mapClassical (fun value => (value.1, (value.2, value.1)))
  let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
    program physical sameWires index layout base modulus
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
  have bounded := power_supported_block_odd physical sameWires layout large base
      modulus index
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_program_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat) :
    (program (oracles := oracles) (services := services)
      physical sameWires index layout base modulus).size ≤
        if width = 0 then 1 else
          2 * (width * (MAC.rowSizeBound width + 1) + 1) + 6 * width + 146 := by
  cases width with
  | zero => exact Nat.le_refl 1
  | succ width =>
      simpa only [program, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using
        power_positive_size (oracles := oracles) (services := services)
          layout physical sameWires base modulus index

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_actual_classical (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires index environment layout base modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((program physical sameWires index layout base modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          2 * width * (2 * width + 13) +
            (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * index)) := by
  cases width with
  | zero => intros; exact Nat.le_refl 0
  | succ width =>
      simpa only [actual, program, Nat.add_assoc, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        power_positive_classical layout physical sameWires base modulus index environment

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_program_resident (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (path : (program (oracles := oracles) (services := services)
      physical sameWires index layout base modulus).Path) :
    (program physical sameWires index layout base modulus).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else
        10 * width + 9 * ClassicalRoutines.NumberTheory.Checked.SignedReduction.signedWidth width
      + 10)) +
      ctx.residentSpace := by
  cases width with
  | zero =>
      refine (Circuit.peakResidentSpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      simpa only [program, extraSpace_eq_bits, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        power_positive_resident layout physical sameWires base modulus index path

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_program_auxiliary (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (path : (program (oracles := oracles) (services := services)
      physical sameWires index layout base modulus).Path) :
    (program physical sameWires index layout base modulus).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (if width = 0 then 0 else
        10 * width + 9 * ClassicalRoutines.NumberTheory.Checked.SignedReduction.signedWidth width
      + 10)) +
      ctx.auxiliarySpace := by
  cases width with
  | zero =>
      refine (Circuit.peakAuxiliarySpace_id (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (ctx := ctx) path).le.trans ?_
      intro axis
      exact Nat.le_add_left _ _
  | succ width =>
      simpa only [program, extraSpace_eq_bits, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        power_positive_auxiliary layout physical sameWires base modulus index path

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_program_allPath_quantumDepth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (path : (program (oracles := oracles) (services := services)
      physical sameWires index layout base modulus).Path) :
    (program physical sameWires index layout base modulus).depth
      Resource.Event.quantumDuration path ≤ 2 * width * (88 * width + 11) + 3 * width := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      exact power_positive_allPath_quantumDepth layout physical sameWires
        base modulus index path

/-- The actual public-width dispatcher retains its complete original execution resource bound. -/
lemma power_program_allPath_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (path : (program (oracles := oracles) (services := services)
      physical sameWires index layout base modulus).Path) :
    ((program physical sameWires index layout base modulus).eventTrace path).length ≤
      2 * width * (90 * width + 14) + 3 * width +
        (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * index)) := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      simpa only [actual, program, Nat.add_assoc, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false] using
        power_positive_allPath_count layout physical sameWires base modulus index path

end
end QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
