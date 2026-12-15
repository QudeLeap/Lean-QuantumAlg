/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Resources
import all QuantumAlg.Primitives.ZReset.Size

/-! # Resources of the actual paid-power stage

The constructor consumes actual caller references; arithmetic interpretations do not select code.
The original physical bank and chronological records remain present [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime
open NormalizedVector ClassicalRoutines.Modular
attribute [local instance] Classical.decEq
open scoped BigOperators
variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)


/-- The actual first H stores both its execution node and native word. -/
lemma headCode_size : (headCode caller noQuantum m ell width).size = 2 := rfl

/-- Both literal feedback choices have one stored native unitary constructor. -/
lemma feedbackProgram_size (inverse : Bool) (separation : Nat)
    (value : CShape.Value (.finite 2)) :
    (feedbackProgram caller noQuantum m ell width inverse separation value).size = 1 := by
  unfold feedbackProgram
  split <;> rfl

/-- The retained-result comparison stores both actual unitary arms. -/
lemma feedbackBit_size (inverse : Bool) (separation : Nat)
    (previous : CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2)) :
    (feedbackBit caller noQuantum m ell width inverse separation previous).size = 5 := by
  change 1 +
    (1 + (feedbackProgram caller noQuantum m ell width inverse separation (.finite 1)).size) +
    (1 + (feedbackProgram caller noQuantum m ell width inverse separation (.finite 0)).size) = 5
  simp only [feedbackProgram_size]

/-- Every stored prefix position pays its branch and sequential constructor. -/
lemma feedbackPrefix_size (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (count : Nat) (bounded : count ≤ position.val) :
    (feedbackPrefix caller noQuantum m ell width inverse outputs position count bounded).size =
      6 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count induction =>
      change 1 +
        (feedbackPrefix caller noQuantum m ell width inverse outputs position count _).size +
        (feedbackBit caller noQuantum m ell width inverse _ _).size = _
      rw [induction, feedbackBit_size]
      omega

/-- Measurement stores every physical identity/X correction arm. -/
lemma measuredReset_size_le
    (result : CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2)) :
    (measuredReset caller noQuantum m ell width result).size ≤ 7 := by
  let output := MAU.Addition.Gidney.Measured.Instruction.finiteOutput
    (control_qubit caller noQuantum m ell width) result
  have bounded := ZReset.circuit_size_le (operations := BitWord.model) (services := .empty)
    (allowAllocation := false) (control caller noQuantum m ell width) output
    (QuditShift.qubitRealizations (StageCtx caller noQuantum m ell width).quantumLayout
      (control caller noQuantum m ell width) (control_qubit caller noQuantum m ell width)
      .empty) 1 (fun amount => by
        change (QuditShift.qubitShiftCircuit _ _ _ .empty amount).size ≤ 1
        unfold QuditShift.qubitShiftCircuit
        split <;> exact le_rfl)
  have dimension := congrArg PNat.val (control_qubit caller noQuantum m ell width)
  exact bounded.trans_eq (by rw [dimension]; norm_num)

/-- The chronological original feedback, H, MZ and reset all remain stored. -/
lemma stageTail_size_le (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) :
    (stageTail caller noQuantum m ell width inverse outputs position).size ≤
      6 * position.val + 12 := by
  have earlierPrefix := feedbackPrefix_size caller noQuantum m ell width inverse outputs position
    position.val le_rfl
  have reset := measuredReset_size_le caller noQuantum m ell width (outputs position)
  change 1 +
    (feedbackPrefix caller noQuantum m ell width inverse outputs position
      position.val le_rfl).size +
    (1 + 2 + (measuredReset caller noQuantum m ell width (outputs position)).size) ≤ _
  omega

/-- Both identity embeddings and every stored paid-power subtree contribute. -/
lemma program_size (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) :
    (program caller noQuantum m ell width inverse outputs base modulus position).size ≤
      (if width = 0 then 1 else
        2 * (width * (MAC.rowSizeBound width + 1) + 1) + 6 * width + 146) +
      6 * position.val + 18 := by
  have child := Power.power_program_size
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val
  have tail := stageTail_size_le caller noQuantum m ell width inverse outputs position
  change 1 + (1 + 2) +
    (1 + (powerCode caller noQuantum m ell width base modulus position).size +
      (1 + (stageTail caller noQuantum m ell width inverse outputs position).size)) ≤ _
  change (powerCode caller noQuantum m ell width base modulus position).size ≤ _ at child
  omega

/-- The same original caller bank remains live beside the paid Power scratch. -/
def extraSpace (width : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.bits (if width = 0 then 0 else
    10 * width + 9 * ClassicalRoutines.NumberTheory.Checked.SignedReduction.signedWidth width + 10))

/-- Native feedback and readout need no additional quantum or classical workspace. -/
lemma program_resident (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    (program caller noQuantum m ell width inverse outputs base modulus position).peakResidentSpace
      path ≤ extraSpace width + (StageCtx caller noQuantum m ell width).residentSpace := by
  have paid := Power.power_program_resident
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val path.2.1
  change (powerCode caller noQuantum m ell width base modulus position).peakResidentSpace
    path.2.1 ≤ extraSpace width + (StageCtx caller noQuantum m ell width).residentSpace at paid
  have original : (StageCtx caller noQuantum m ell width).residentSpace ≤
      extraSpace width + (StageCtx caller noQuantum m ell width).residentSpace :=
    fun _ => Nat.le_add_left _ _
  have firstEq := Circuit.peakResidentSpace_embed (model := model) (allowAllocation := true)
    (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
    (headCode caller noQuantum m ell width) path.1
  have lastEq := Circuit.peakResidentSpace_embed (model := model) (allowAllocation := true)
    (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
    (stageTail caller noQuantum m ell width inverse outputs position) path.2.2
  have inner := Circuit.peakResidentSpace_seq (model := model)
    (powerCode caller noQuantum m ell width base modulus position)
    (Circuit.embed (model := model) (allowAllocation := true)
      (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
      (stageTail caller noQuantum m ell width inverse outputs position)) path.2
  have outer := Circuit.peakResidentSpace_seq (model := model)
    (Circuit.embed (model := model) (allowAllocation := true)
      (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
      (headCode caller noQuantum m ell width))
    ((powerCode caller noQuantum m ell width base modulus position).seq
      (Circuit.embed (model := model) (allowAllocation := true)
        (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
        (stageTail caller noQuantum m ell width inverse outputs position))) path
  exact outer.trans_le (SpacePool.max_le (firstEq.le.trans original)
    (inner.trans_le (SpacePool.max_le paid (lastEq.le.trans original))))

/-- Actual scratch lifetimes take their maximum while original auxiliary wires remain live. -/
lemma program_auxiliary (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    (program caller noQuantum m ell width inverse outputs base modulus position).peakAuxiliarySpace
      path ≤ extraSpace width + (StageCtx caller noQuantum m ell width).auxiliarySpace := by
  have paid := Power.power_program_auxiliary
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val path.2.1
  change (powerCode caller noQuantum m ell width base modulus position).peakAuxiliarySpace
    path.2.1 ≤ extraSpace width + (StageCtx caller noQuantum m ell width).auxiliarySpace at paid
  have original : (StageCtx caller noQuantum m ell width).auxiliarySpace ≤
      extraSpace width + (StageCtx caller noQuantum m ell width).auxiliarySpace :=
    fun _ => Nat.le_add_left _ _
  have firstEq := Circuit.peakAuxiliarySpace_embed (model := model) (allowAllocation := true)
    (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
    (headCode caller noQuantum m ell width) path.1
  have lastEq := Circuit.peakAuxiliarySpace_embed (model := model) (allowAllocation := true)
    (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
    (stageTail caller noQuantum m ell width inverse outputs position) path.2.2
  have inner := Circuit.peakAuxiliarySpace_seq (model := model)
    (powerCode caller noQuantum m ell width base modulus position)
    (Circuit.embed (model := model) (allowAllocation := true)
      (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
      (stageTail caller noQuantum m ell width inverse outputs position)) path.2
  have outer := Circuit.peakAuxiliarySpace_seq (model := model)
    (Circuit.embed (model := model) (allowAllocation := true)
      (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
      (headCode caller noQuantum m ell width))
    ((powerCode caller noQuantum m ell width base modulus position).seq
      (Circuit.embed (model := model) (allowAllocation := true)
        (ContextEmbedding.identity (StageCtx caller noQuantum m ell width))
        (stageTail caller noQuantum m ell width inverse outputs position))) path
  exact outer.trans_le (SpacePool.max_le (firstEq.le.trans original)
    (inner.trans_le (SpacePool.max_le paid (lastEq.le.trans original))))

/-- The actual feedback/H/MZ/reset time counts selected gates with the model's durations. -/
lemma stageTail_quantumTime (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits)
    (path : (stageTail caller noQuantum m ell width inverse outputs position).Path) :
    (stageTail caller noQuantum m ell width inverse outputs position).quantumTime path ≤
      position.val + 2 := by
  have phases := Circuit.depth_le_weightedCount_of_pool_le _ Resource.Event.quantumDuration _
    path.1 (Measured.Resources.measuredFeedbackPrefix_events caller noQuantum m ell width
      inverse outputs position position.val le_rfl path.1)
  have reset := Circuit.depth_le_weightedCount_of_pool_le _ Resource.Event.quantumDuration _
    path.2.2 (Measured.Resources.measuredControlReset_events caller noQuantum m ell width
      (outputs position) path.2.2)
  simp only [Measured.Resources.oneQubit, Measured.Resources.oneMeasurement,
    ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_singleton, Resource.Event.quantumDuration,
    Nat.one_mul, Nat.mul_one, Nat.zero_add] at phases reset
  have lastH : (Circuit.unitary (operations := BitWord.model) (classicalOracles := .empty)
      (allowAllocation := false) (single caller noQuantum m ell width Gate.HOp)).quantumTime
      path.2.1 = 1 := rfl
  have readoutEq := Circuit.quantumTime_seq
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := .empty)
      (allowAllocation := false) (single caller noQuantum m ell width Gate.HOp))
    (measuredReset caller noQuantum m ell width (outputs position)) path.2.1 path.2.2
  have readoutBound := readoutEq.trans_le (Nat.add_le_add lastH.le reset)
  have total := Circuit.quantumTime_seq
    (feedbackPrefix caller noQuantum m ell width inverse outputs position position.val le_rfl)
    (readout caller noQuantum m ell width (outputs position)) path.1 path.2
  exact total.trans_le (Nat.add_le_add phases readoutBound)

/-- Identity embeddings retain the exact dependency expression of the same path. -/
lemma program_quantumTime_eq (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    (program caller noQuantum m ell width inverse outputs base modulus position).quantumTime path =
      1 + ((powerCode caller noQuantum m ell width base modulus position).quantumTime path.2.1 +
        (stageTail caller noQuantum m ell width inverse outputs position).quantumTime path.2.2) :=
  rfl

/-- Every complete actual path includes paid Power, feedback and both native H gates. -/
lemma program_quantumTime (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    (program caller noQuantum m ell width inverse outputs base modulus position).quantumTime path ≤
      (2 * width * (88 * width + 11) + 3 * width) +
      position.val + 3 := by
  have paid := Power.power_program_allPath_quantumDepth
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val path.2.1
  have tail := stageTail_quantumTime caller noQuantum m ell width inverse outputs position path.2.2
  change (powerCode caller noQuantum m ell width base modulus position).quantumTime
    path.2.1 ≤ _ at paid
  calc
    _ = 1 + (_ + _) := program_quantumTime_eq caller noQuantum m ell width inverse outputs
      base modulus position path
    _ ≤ 1 + ((2 * width * (88 * width + 11) + 3 * width) + (position.val + 2)) :=
      Nat.add_le_add_left (Nat.add_le_add paid tail) 1
    _ = _ := by omega

/-- The original tail ledger retains prior phases, its final H, MZ and selected reset. -/
def tailPool (position : Nat) : ResourcePool model :=
  position • Measured.Resources.oneQubit +
    (Measured.Resources.oneQubit +
      (Measured.Resources.oneMeasurement + Measured.Resources.oneQubit))

/-- This is the original tail's complete actual pool, independently of its selected cells. -/
lemma stageTail_pool (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits)
    (path : (stageTail caller noQuantum m ell width inverse outputs position).Path) :
    (stageTail caller noQuantum m ell width inverse outputs position).resourcePool path ≤
      tailPool position.val := by
  have earlierPrefix := Measured.Resources.measuredFeedbackPrefix_events caller noQuantum m ell
    width
    inverse outputs position position.val le_rfl path.1
  have reset := Measured.Resources.measuredControlReset_events caller noQuantum m ell width
    (outputs position) path.2.2
  have readout := Measured.Resources.seq_pool _ _ path.2 Measured.Resources.oneQubit
    (Measured.Resources.oneMeasurement + Measured.Resources.oneQubit) (le_refl _) reset
  exact Measured.Resources.seq_pool _ _ path _ _ earlierPrefix readout

/-- Monotonicity of the complete ledger bounds its actual chronological leaf count. -/
private lemma trace_length_of_pool {ctx : RuntimeCtx .quantum} {allocate : Bool}
    (code : Circuit model ctx ctx allocate) (path : code.Path) (pool : ResourcePool model)
    (bounded : code.resourcePool path ≤ pool) :
    (code.eventTrace path).length ≤ ResourcePool.weightedCount (fun _ => 1) pool := by
  have counted := ResourcePool.weightedCount_mono (fun _ => 1) bounded
  simpa [Circuit.resourcePool, ResourcePool.weightedCount_ofList] using counted

/-- A tail ledger contains no native classical instruction. -/
lemma stageTail_classical (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits)
    (path : (stageTail caller noQuantum m ell width inverse outputs position).Path) :
    Reduction.classicalOperations
      ((stageTail caller noQuantum m ell width inverse outputs position).eventTrace path) = 0 := by
  have counted := ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (stageTail_pool caller noQuantum m ell width inverse outputs position path)
  have bounded : Reduction.classicalOperations
      ((stageTail caller noQuantum m ell width inverse outputs position).eventTrace path) ≤ 0 := by
    simpa [Circuit.resourcePool, ResourcePool.weightedCount_ofList,
      Reduction.classicalOperations, tailPool, Measured.Resources.oneQubit,
      Measured.Resources.oneMeasurement, Resource.Event.classicalOperationWeight] using counted
  exact Nat.eq_zero_of_le_zero bounded

/-- MZ remains an actual counted event even though its quantum-only duration is zero. -/
lemma stageTail_count (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits)
    (path : (stageTail caller noQuantum m ell width inverse outputs position).Path) :
    ((stageTail caller noQuantum m ell width inverse outputs position).eventTrace path).length ≤
      position.val + 3 := by
  have counted := trace_length_of_pool _ path _
    (stageTail_pool caller noQuantum m ell width inverse outputs position path)
  simpa [tailPool, Measured.Resources.oneQubit, Measured.Resources.oneMeasurement] using counted

/-- The real complete path keeps the original H, paid Power and readout ledgers in order. -/
lemma program_trace (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    (program caller noQuantum m ell width inverse outputs base modulus position).eventTrace path =
      [.gate .singleQubit] ++
        ((powerCode caller noQuantum m ell width base modulus position).eventTrace path.2.1 ++
          (stageTail caller noQuantum m ell width inverse outputs position).eventTrace path.2.2) :=
  rfl


/-- The independent scalar ledger sum retains the first H and the measured tail. -/
private lemma count_addition (paid tail limit position : Nat)
    (paidBound : paid ≤ limit) (tailBound : tail ≤ position + 3) :
    1 + (paid + tail) ≤ limit + position + 4 := by omega

/-- The general bound counts actual classical, measurement and gate events separately from time. -/
lemma program_count (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
      path).length ≤
      2 * width * (90 * width + 14) + 3 * width +
        (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * position.rev.val)) +
        position.val + 4 := by
  have paid := Power.power_program_allPath_count
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val path.2.1
  have tail := stageTail_count caller noQuantum m ell width inverse outputs position path.2.2
  change ((powerCode caller noQuantum m ell width base modulus position).eventTrace
    path.2.1).length ≤ _ at paid
  have same := congrArg List.length
    (program_trace caller noQuantum m ell width inverse outputs base modulus position path)
  have counted :
      ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
        path).length =
      1 + (((powerCode caller noQuantum m ell width base modulus position).eventTrace
        path.2.1).length +
        ((stageTail caller noQuantum m ell width inverse outputs position).eventTrace
          path.2.2).length) := by
    simpa only [List.length_append, List.length_singleton] using same
  exact counted.trans_le (count_addition _ _ _ position.val paid tail)

/-- Every quantum coordinate of the same path includes the real unchanged physical tail. -/
lemma program_quantumPool (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path)
    (pool : ResourcePool model)
    (paid : ResourcePool.ofList (Reduction.quantumEvents
      ((powerCode caller noQuantum m ell width base modulus position).eventTrace
        path.2.1)) ≤ pool) :
    ResourcePool.ofList (Reduction.quantumEvents
      ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
        path)) ≤ Measured.Resources.oneQubit + (pool + tailPool position.val) := by
  have tail := (Capacity.capacity_quantum_pool_le
    ((stageTail caller noQuantum m ell width inverse outputs position).eventTrace
      path.2.2)).trans
      (stageTail_pool caller noQuantum m ell width inverse outputs position path.2.2)
  rw [program_trace, Reduction.quantumEvents_append, Reduction.quantumEvents_append,
    ResourcePool.ofList_append, ResourcePool.ofList_append]
  change Measured.Resources.oneQubit + (_ + _) ≤ _
  exact add_le_add (le_refl _) (add_le_add paid tail)

/-- On every actual typed path, feedback and readout preserve the paid classical count. -/
lemma program_classical_eq (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits)
    (path : (program caller noQuantum m ell width inverse outputs base modulus position).Path) :
    Reduction.classicalOperations
      ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
        path) = Reduction.classicalOperations
      ((powerCode caller noQuantum m ell width base modulus position).eventTrace path.2.1) := by
  rw [program_trace, Reduction.classicalOperations_append, Reduction.classicalOperations_append,
    stageTail_classical]
  change 0 + (_ + 0) = _
  simp only [Nat.add_zero, Nat.zero_add]

/-- Feedback selection and physical readout add no hidden classical-operation leaves. -/
lemma program_classical (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
      environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      2 * width * (2 * width + 13) +
        (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * position.rev.val)) := by
  dsimp only
  let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
    environment
  let : Fintype chosen.1 := chosen.2.1
  intro original outcome
  let path := (chosen.2.2.record original outcome).2
  have paid := Power.power_actual_classical
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val environment original outcome.2.1
  change Reduction.classicalOperations
    ((powerCode caller noQuantum m ell width base modulus position).eventTrace path.2.1) ≤ _ at paid
  exact (program_classical_eq caller noQuantum m ell width inverse outputs base modulus position
    path).trans_le paid

/-- Strong supported odd arithmetic retains the original measured feedback coordinates. -/
def OddBounds (width index position : Nat) (events : List (Resource.Event model)) (time : Nat) :
    Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
      Measured.Resources.oneQubit +
        (Clean.oddPool (oracles := .empty) (services := .empty) width + tailPool position) ∧
    time ≤ 2 * width * MAC.oddRowTime width + 3 * width + position + 3 ∧
    Reduction.classicalOperations events ≤
      2 * width * (2 * width + 13) + 5 + (30 * width + 72) + (1 + 3 * index)

/-- The actual physical Power record retains its supported odd resource bound. -/
private lemma physical_power_odd (ctx : RuntimeCtx .quantum) (width : Nat)
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (large : 5 ≤ width + 1) (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : model.Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := Power.positiveActual (oracles := .empty) (services := .empty)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires base modulus index
        environment
    let code := Power.positiveProgram (oracles := .empty) (services := .empty)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires base modulus index
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      Power.OddBounds (oracles := .empty) (services := .empty) (width + 1) index
        (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (store, hidden) outcome).2) := by
  exact Power.power_positive_odd_bounds
    (ctx := ctx) (Data := Physical.Registers (width + 1))
    (encoding := Physical.encoding (width + 1)) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires large base modulus index
    environment store positive strict odd

/-- Independent matrix multiplication preserves a zero actual middle operator. -/
private lemma resource_sandwich_zero {R : Register} (left middle right : HilbertOperator R)
    (zero : middle = 0) : left * middle * right = 0 := by
  rw [zero, mul_zero, zero_mul]

/-- A genuine typed path combines the paid child coordinates with the original stage tail. -/
private lemma odd_path (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell (width + 1)) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 2)))
    (position : Fin bits)
    {path : (program caller noQuantum m ell (width + 1) inverse outputs base modulus position).Path}
    (paid : Power.OddBounds (oracles := .empty) (services := .empty) (width + 1)
      position.rev.val
      ((powerCode caller noQuantum m ell (width + 1) base modulus position).eventTrace path.2.1)
      ((powerCode caller noQuantum m ell (width + 1) base modulus position).quantumTime path.2.1)) :
    OddBounds (width + 1) position.rev.val position.val
      ((program caller noQuantum m ell (width + 1) inverse outputs base modulus
        position).eventTrace path)
      ((program caller noQuantum m ell (width + 1) inverse outputs base modulus
        position).quantumTime path) := by
  have pool := program_quantumPool caller noQuantum m ell (width + 1) inverse outputs base
    modulus position path _ paid.1
  have tail := stageTail_quantumTime caller noQuantum m ell (width + 1) inverse outputs position
    path.2.2
  refine ⟨pool, ?_, ?_⟩
  · rw [program_quantumTime_eq]
    have childTime := paid.2.1
    omega
  · exact (program_classical_eq caller noQuantum m ell (width + 1) inverse outputs base
      modulus position path).trans_le paid.2.2

/-- A nonzero actual whole-stage record inherits the paid child's exact odd resource allowance. -/
lemma positive_odd_bounds (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell (width + 1)) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) (large : 5 ≤ width + 1)
    (store : Store (StageCtx caller noQuantum m ell (width + 1)))
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := actual caller noQuantum m ell (width + 1) inverse outputs base modulus position
      environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds (width + 1) position.rev.val position.val
        ((program caller noQuantum m ell (width + 1) inverse outputs base modulus
          position).eventTrace
          (chosen.2.2.record (store, hidden) outcome).2)
        ((program caller noQuantum m ell (width + 1) inverse outputs base modulus
          position).quantumTime
          (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have paid := physical_power_odd (StageCtx caller noQuantum m ell (width + 1)) width
    (context_wires caller noQuantum m ell (width + 1)) large base modulus position.rev.val
    environment store positive strict odd hidden outcome.2.1
  rcases paid with zero | paid
  · left
    have factor := positive_operator caller noQuantum m ell width inverse outputs base modulus
      position environment (store, hidden) outcome
    exact factor.trans (resource_sandwich_zero
      (R := (StageCtx caller noQuantum m ell (width + 1)).register) _ _ _ zero)
  · right
    exact odd_path caller noQuantum m ell width inverse outputs base modulus position paid

/-- The public-width constructor keeps the same actual strong resources on the odd domain. -/
lemma actual_odd_bounds (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) (large : 5 ≤ width)
    (store : Store (StageCtx caller noQuantum m ell width))
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ width)
    (odd : (BitVec.ofNat width (store.read modulus).toNat).getLsbD 0 = true) :
    let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
      environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds width position.rev.val position.val
        ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
          (chosen.2.2.record (store, hidden) outcome).2)
        ((program caller noQuantum m ell width inverse outputs base modulus position).quantumTime
          (chosen.2.2.record (store, hidden) outcome).2) := by
  cases width with
  | zero => omega
  | succ width =>
      exact positive_odd_bounds caller noQuantum m ell width inverse outputs base modulus position
        environment large store positive strict odd

/-- A positive returned full CQ block carries the resources of its genuine original record. -/
lemma supported_block_odd (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) (large : 5 ≤ width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (StageCtx caller noQuantum m ell width) Reference (model.HiddenState × History))
    (domain : ∀ original, 0 < (state.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true)
    (result : Store (StageCtx caller noQuantum m ell width) × (model.HiddenState × (History ×
      (program caller noQuantum m ell width inverse outputs base modulus position).Path)))
    (positive : 0 < (((program caller noQuantum m ell width inverse outputs base modulus
      position).execute environment Reference state).block result).mass) :
    OddBounds width position.rev.val position.val
      ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
        result.2.2.2)
      ((program caller noQuantum m ell width inverse outputs base modulus position).quantumTime
        result.2.2.2) := by
  let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
    environment
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference state result positive
  have valid := domain original inputPositive
  have bounded := actual_odd_bounds caller noQuantum m ell width inverse outputs base modulus
    position environment large original.1 valid.1 valid.2.1 valid.2.2 original.2.1 outcome
  have resources := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resources

/-- AlgorithmRun support uses the same actual Store, history and path. -/
lemma run_supports_odd (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) (large : 5 ≤ width)
    {shape : CShape} (output : Output (StageCtx caller noQuantum m ell width) shape)
    (Reference : Register)
    (input : ExecutionState (Store (StageCtx caller noQuantum m ell width) × model.HiddenState)
      ((StageCtx caller noQuantum m ell width).register.prod Reference))
    (domain : ∀ original, 0 < (input.block original).mass →
      0 < (original.1.read modulus).toNat ∧ (original.1.read modulus).toNat < 2 ^ width ∧
        (BitVec.ofNat width (original.1.read modulus).toNat).getLsbD 0 = true) :
    let run : AlgorithmRun model (StageCtx caller noQuantum m ell width)
      (StageCtx caller noQuantum m ell width) shape :=
      ⟨program caller noQuantum m ell width inverse outputs base modulus position, output⟩
    ∀ path, run.Supports environment Reference input path →
      OddBounds width position.rev.val position.val (run.code.eventTrace path)
        (run.code.quantumTime path) := by
  dsimp only
  intro path supported
  let initial := input.mapClassical (fun value => (value.1, (value.2, value.1)))
  let code := program caller noQuantum m ell width inverse outputs base modulus position
  change 0 < (((code.execute environment Reference initial).mapClassical
    (fun record => record.2.2.2)).block path).mass at supported
  obtain ⟨result, samePath, positive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff (code.execute environment Reference initial)
      (fun record => record.2.2.2) path).mp supported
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
  have bounded := supported_block_odd caller noQuantum m ell width inverse outputs base modulus
    position environment large Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
