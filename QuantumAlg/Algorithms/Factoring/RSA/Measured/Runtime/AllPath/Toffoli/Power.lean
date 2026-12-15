/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources.Coordinates
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Resources.Native
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Gates
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Tail.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Offset
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Bits
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Gates
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Streaming.Gates

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Circuit
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Adder
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Complete
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Active
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Preparation
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Preparation
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Dyadic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Comparison.Gates
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Resources
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Resources

/-!
# Native costs on arbitrary stored paths of measured modular powering

Independent branch choices need not agree with each other or with the stored word.
Count each coordinate through the same actual program, retaining the missing low
carry row and the two omitted repair bits in the CNOT estimate.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EncodedBit
open MAU.Addition.Gidney.Measured MAU.Addition.Gidney.Measured.Runtime

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx outside inner : RuntimeCtx .quantum} {alloc : Bool}

/-- A native gate count on every path, without a source or support assumption. -/
def NativeBound (gate : AlgorithmGate.Coordinate)
    (code : Circuit Model ctx outside alloc) (amount : Nat) : Prop :=
  ∀ path, ResourcePool.count (model := Model) (.gate gate)
    (code.resourcePool path) ≤ amount

namespace NativeBound

variable {a b : Nat}

section

variable {gate : AlgorithmGate.Coordinate}

/-- Three allowances in native gate order. -/
def axis (gate : AlgorithmGate.Coordinate) (toffoli cnot single : Nat) : Nat :=
  match gate with
  | .toffoli => toffoli
  | .cnot => cnot
  | .singleQubit => single

def multiplicity (gate : AlgorithmGate.Coordinate) : GateSpec encoding → Nat :=
  match gate with
  | .toffoli => GateSpec.toffoliMultiplicity
  | .cnot => GateSpec.cnotMultiplicity
  | .singleQubit => GateSpec.xMultiplicity

lemma relax {code : Circuit Model ctx outside alloc} (bound : NativeBound gate code a)
    (larger : a ≤ b) : NativeBound gate code b :=
  fun path => (bound path).trans larger

lemma seq {first : Circuit Model ctx inner alloc} {last : Circuit Model inner outside alloc}
    (left : NativeBound gate first a) (right : NativeBound gate last b) :
    NativeBound gate (first.seq last) (a + b) := by
  intro path
  rw [Circuit.resourcePool_count_seq]
  exact Nat.add_le_add (left path.1) (right path.2)

lemma range (count : Nat) (body : Fin count → Circuit Model ctx ctx alloc) (amount : Nat)
    (each : ∀ index, NativeBound gate (body index) amount) :
    NativeBound gate (Circuit.forRange count body) (count * amount) := by
  induction count with
  | zero =>
      rw [Nat.zero_mul]
      exact fun _ => Nat.le_refl 0
  | succ count ih =>
      have tail := ih (fun i => body i.succ) (fun i => each i.succ)
      exact ((each 0).seq tail).relax (by rw [Nat.succ_mul, Nat.add_comm])

lemma events {code : Circuit Model ctx outside alloc}
    (bound : ∀ path, (code.eventTrace path).length ≤ a) : NativeBound gate code a := by
  intro path
  exact (Multiset.count_le_card _ _).trans (bound path)

lemma ordered {first second : Circuit Model ctx ctx false} (backward : Bool)
    (left : NativeBound gate first a) (right : NativeBound gate second b) :
    NativeBound gate (Carry.orderedCode backward first second) (a + b) := by
  cases backward
  · exact left.seq right
  · exact (right.seq left).relax (Nat.add_comm _ _).le

end

variable (gate : AlgorithmGate.Coordinate) (physical : QubitLayout encoding.width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (source : CInputRef ctx (.unsignedWord width))

lemma gates (word : List (GateSpec encoding)) :
    NativeBound gate (.unitary (native physical same word) : Circuit Model ctx ctx false)
      (word.map (multiplicity gate)).sum := by
  intro path
  change ResourcePool.count (model := Model) (.gate gate)
    (ResourcePool.ofList ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
      (GateSpec.programList physical .empty word)).eventTrace BitWord.model .empty)) ≤ _
  rw [unitaryOfEqualWires_trace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost _ BitWord.model .empty]
  cases gate with
  | toffoli => exact (NativeResources.word_toffoli_count physical word).le
  | cnot => exact (NativeResources.word_cnot_count physical word).le
  | singleQubit => exact (NativeResources.word_singleQubit_count physical word).le

lemma bit (index : Fin width) (yes no : List (GateSpec encoding)) (limit : Nat)
    (y : (yes.map (multiplicity gate)).sum ≤ limit)
    (n : (no.map (multiplicity gate)).sum ≤ limit) :
    NativeBound gate (bitChoice physical same source index yes no) limit := by
  intro path
  cases path with
  | inl chosen => exact (gates gate physical same yes chosen).trans y
  | inr chosen => exact (gates gate physical same no chosen).trans n

lemma row (backward : Bool) (index : Fin width) (yes no : List (GateSpec encoding))
    (limit : Nat) (y : (yes.map (multiplicity gate)).sum ≤ limit)
    (n : (no.map (multiplicity gate)).sum ≤ limit) :
    NativeBound gate (Carry.row backward physical same source index yes no) limit := by
  apply bit gate
  · cases backward <;> simpa [Carry.orderedWord] using y
  · cases backward <;> simpa [Carry.orderedWord] using n

/-- A full position has two Toffolis and at most seven CNOTs.
The low position has at most three CNOTs. Reversal preserves both counts. -/
lemma carry (clean backward : Bool) :
    ∀ {length : Nat} (layout : CarryLayout encoding length) (within : length ≤ width),
      NativeBound gate (Carry.code clean backward physical same source layout within)
        (axis gate (2 * length) (7 * length - 4) 0) := by
  intro length
  induction length with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ length ih =>
      intro layout within
      have top := row gate physical same source backward (Carry.position within)
        (Carry.top layout true) (Carry.top layout false) (axis gate 0 1 0)
        (by cases gate <;> exact le_rfl) (by simp [Carry.top])
      rw [Carry.code.eq_def]
      by_cases positive : 0 < length
      · simp only [dite_eq_left positive]
        have descending := row gate physical same source backward (Carry.position within)
          (Carry.descending layout true positive) (Carry.descending layout false positive)
          (axis gate 1 2 0) (by cases gate <;> exact le_rfl)
          (by cases gate <;> simp [axis, multiplicity, Carry.descending, affineToffoliGates,
            GateSpec.toffoliMultiplicity, GateSpec.cnotMultiplicity, GateSpec.xMultiplicity])
        have ascending := row gate physical same source backward (Carry.position within)
          (Carry.ascending layout true positive) (Carry.ascending layout false positive)
          (axis gate 1 4 0) (by cases gate <;> exact le_rfl)
          (by cases gate <;> simp [axis, multiplicity, Carry.ascending, affineToffoliGates,
            GateSpec.toffoliMultiplicity, GateSpec.cnotMultiplicity, GateSpec.xMultiplicity])
        have last := ordered backward (ih layout.lower (by omega))
          (ordered backward top ascending)
        split
        · have empty : NativeBound gate
              (Circuit.id (model := Model) ctx : Circuit Model ctx ctx false) 0 :=
            fun _ => Nat.le_refl 0
          exact (ordered backward empty last).relax (by cases gate <;> simp [axis]; omega)
        · exact (ordered backward descending last).relax (by cases gate <;> simp [axis] <;> omega)
      · simp only [dite_eq_right positive]
        have low := row gate physical same source backward ⟨0, by omega⟩
          (Carry.low layout true) (Carry.low layout false) (axis gate 1 2 0)
          (by cases gate <;> simp [Carry.low, axis, multiplicity, GateSpec.toffoliMultiplicity,
            GateSpec.cnotMultiplicity, GateSpec.xMultiplicity])
          (by simp [Carry.low])
        exact (ordered backward top low).relax (by cases gate <;> simp [axis] <;> omega)

open Streaming

variable (layout : Layout encoding width) (wide : 2 ≤ width)
  (output : Fin (width - 2) → CWriteRef ctx (.finite 2))

private def atomLimit (gate : AlgorithmGate.Coordinate) : Atom width → Nat
  | .compute _ => axis gate 1 2 0
  | .extract _ => axis gate 0 2 0
  | .vent _ _ => axis gate 0 0 2
  | .finish _ => axis gate 0 1 0

private lemma atom (step : Atom width) :
    NativeBound gate (atomCode layout wide physical same source output step)
      (atomLimit gate step) := by
  cases step with
  | compute index =>
      apply bit gate physical same source (carryPosition index)
        (computeGates layout wide index true) (computeGates layout wide index false)
        (axis gate 1 2 0)
      all_goals
        by_cases zero : index.val = 0 <;> cases gate <;>
          simp [computeGates, zero, affineToffoliGates, multiplicity, axis,
            GateSpec.toffoliMultiplicity, GateSpec.cnotMultiplicity, GateSpec.xMultiplicity]
  | extract index =>
      exact (gates gate physical same (layout.extractCarryGates index)).relax (by
        unfold Layout.extractCarryGates
        split <;> cases gate <;> simp [multiplicity, axis, atomLimit, GateSpec.toffoliMultiplicity,
          GateSpec.cnotMultiplicity, GateSpec.xMultiplicity])
  | vent index positive =>
      intro path
      let inst := selectedInstruction layout wide 0 (.vent index positive)
      have coords := Instruction.circuit_coordinates (oracles := .empty)
        (operations := BitWord.model) (services := .empty) physical same output inst path
      cases gate with
      | toffoli => exact (Instruction.circuit_toffoli_count physical same output inst path).le
      | cnot => exact coords.1.le
      | singleQubit => exact coords.2.2
  | finish index =>
      exact bit gate physical same source (carryPosition index)
        (finishGates layout wide index true) (finishGates layout wide index false)
        (axis gate 0 1 0) (by cases gate <;> exact le_rfl) (by simp [finishGates])

private lemma stream (steps : List (Atom width)) :
    NativeBound gate (wordCode layout wide physical same source output steps)
      (steps.map (atomLimit gate)).sum := by
  induction steps with
  | nil => exact fun _ => Nat.le_refl 0
  | cons first rest ih => exact (atom gate physical same source layout wide output first).seq ih

private lemma stream_limit (width : Nat) :
    ((word width).map (atomLimit gate)).sum ≤ (width - 1) * axis gate 1 5 2 := by
  have sum (count : Nat) (indices : Fin count → Fin (width - 1)) :
      (((List.ofFn fun index => stepWord (indices index)).flatten).map (atomLimit gate)).sum ≤
        count * axis gate 1 5 2 := by
    induction count with
    | zero => simp
    | succ count ih =>
        rw [List.ofFn_succ, List.flatten_cons, List.map_append, List.sum_append,
          Nat.succ_mul, Nat.add_comm (count * _)]
        refine Nat.add_le_add ?_ (ih (fun i => indices i.succ))
        unfold stepWord
        split <;> cases gate <;> simp [axis, atomLimit]
  exact sum (width - 1) id

/-- The stream selects one addition bit per position. Its repair carry omits two bits. -/
lemma adder :
    NativeBound gate (Adder.wideCode layout wide physical same source output)
      (axis gate (3 * width) (13 * width - 19) (6 * width)) := by
  have offset : NativeBound gate (offsetCode layout physical same source)
      (width * axis gate 0 1 0) :=
    range width (offsetBit layout physical same source) _ fun i =>
      bit gate physical same source i [offsetGate layout i] [] (axis gate 0 1 0)
        (by cases gate <;> exact le_rfl) (by exact Nat.zero_le _)
  have headStep := (stream gate physical same source layout wide output (word width)).relax
    (stream_limit gate width)
  have flip := (gates gate physical same layout.complementGates).relax
    (b := axis gate 0 0 width) (by
    cases gate <;> simp [Layout.complementGates, List.map_ofFn, Function.comp_def,
      multiplicity, axis, GateSpec.toffoliMultiplicity, GateSpec.cnotMultiplicity,
      GateSpec.xMultiplicity])
  have phases : NativeBound gate (Tail.phaseCode layout physical same output)
      ((width - 2) * axis gate 0 0 1) := by
    refine range (width - 2) (Tail.phaseBit layout physical same output) _ ?_
    intro i path
    let inst : Instruction encoding (width - 2) := .phase (layout.dirty i) i
    have coords := Instruction.circuit_coordinates (oracles := .empty)
      (operations := BitWord.model) (services := .empty) physical same output inst path
    cases gate with
    | toffoli => exact (Instruction.circuit_toffoli_count physical same output inst path).le
    | cnot => exact coords.1.le
    | singleQubit => exact coords.2.2
  have fixes := carry gate physical same source false false layout.carryLayout (Nat.sub_le width 2)
  have tail := flip.seq (phases.seq (fixes.seq (phases.seq flip)))
  exact ((offset.seq headStep).seq tail).relax (by cases gate <;> simp [axis] <;> omega)

open ClassicalWorkspace Instrument MAU.Addition.Gidney.Measured.Runtime.Reduction

/-- Lifting a bound through actual workspace allocation preserves every path. -/
lemma scopedProgram (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum}
      (cells : Cells inner shapes), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit Model inner inner)
    (limit : Nat)
    (each : ∀ {inner} cells distinct transport fresh same extension,
      NativeBound gate (body (inner := inner) cells distinct transport fresh same extension)
        limit) :
    NativeBound gate (withCellsWithQuantumWires (model := Model) ctx shapes body) limit :=
  withCellsWithQuantumWiresFrom_property (model := Model) (Transport.id ctx) rfl
    shapes body (fun _ _ code => NativeBound gate code limit)
    (by
      intro inner transport same key shape fresh code bounded path
      exact bounded path) each

lemma branch (input : CInputRef ctx .bit) {yes no : Circuit Model ctx outside alloc}
    (y : NativeBound gate yes a) (n : NativeBound gate no a) :
    NativeBound gate (.ifBit input yes no) a := by
  intro selected
  cases selected with
  | inl chosen => exact y chosen
  | inr chosen => exact n chosen

lemma inactive (input : CInputRef ctx .bit) {active : Circuit Model ctx ctx alloc}
    (bound : NativeBound gate active a) :
    NativeBound gate (.ifBit input (Circuit.id (model := Model) ctx) active) a :=
  branch gate input (fun _ => Nat.zero_le _) bound

variable (frame : MAU.Addition.Gidney.Measured.Reduction.Layout encoding width)
  (scratch : Scratch ctx width)

lemma compare :
    NativeBound gate (Comparison.complete frame wide physical same source scratch.negative
      scratch.isZero) (axis gate (4 * width + 5) (14 * width - 11) 3) := by
  have pair : NativeBound gate (.unitary (native physical same frame.activePairGates) :
      Circuit Model ctx ctx false) (axis gate 1 0 0) := by
    cases gate <;> exact gates _ physical same frame.activePairGates
  have flag : NativeBound gate (.unitary (native physical same (Comparison.flagGates frame)) :
      Circuit Model ctx ctx false) (axis gate 0 1 0) := by
    cases gate <;> exact gates _ physical same (Comparison.flagGates frame)
  let negative := Comparison.preparedRead scratch.negative
  have first := carry gate physical same negative true false (frame.comparisonLayout wide) le_rfl
  have last := carry gate physical same negative true true
    (frame.comparisonLowerLayout wide) (by omega)
  have body := pair.seq (first.seq (last.seq (flag.seq pair)))
  have start : NativeBound gate (Comparison.prepare source scratch.negative scratch.isZero) 3 :=
    events (fun _ => Nat.le_refl 3)
  exact (start.seq (inactive gate (.storage scratch.isZero.toCStorageRef) body)).relax
    (by cases gate <;> simp [axis] <;> omega)

lemma reduce (offset : CInputRef ctx (.unsignedWord width)) :
    NativeBound gate (Reduction.code frame wide physical same source offset scratch output)
      (axis gate (14 * width + 14) (54 * width - 57) (12 * width + 14)) := by
  have first := compare gate physical same scratch.thresholdRead wide frame scratch
  have last := compare gate physical same offset wide frame scratch
  have add := adder gate physical same offset frame.adderLayout wide output
  have restore := adder gate physical same scratch.negativeRead frame.adderLayout wide output
  have toggle : NativeBound gate (.unitary (native physical same frame.toggleFlagGates) :
      Circuit Model ctx ctx false) (axis gate 1 0 0) := by
    cases gate <;> exact gates _ physical same frame.toggleFlagGates
  have testPaid : NativeBound gate (Reduction.test source offset scratch) 2 :=
    events (fun _ => Nat.le_refl 2)
  have body := first.seq (add.seq (toggle.seq (restore.seq last)))
  have one : NativeBound gate (ClassicalRoutines.CounterDispatch.Native.leaf
      (allowAllocation := false) (Reduction.differenceOp source offset scratch)) 1 :=
    events (fun _ => Nat.le_refl 1)
  have charged := one.seq body
  exact (testPaid.seq (inactive gate scratch.zeroRead charged)).relax
    (by cases gate <;> simp [axis] <;> omega)

def rowLimit (gate : AlgorithmGate.Coordinate) (w : Nat) : Nat :=
  axis gate (14 * w + 15) (54 * w - 56) (12 * w + 15)

lemma strict (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    NativeBound gate (Capacity.strictProgram frame wide physical same modulus source)
      (rowLimit gate width) := by
  unfold Capacity.strictProgram
  apply scopedProgram gate
  intro inside cells distinct transport fresh eq extension
  let lifted := same.trans (quantumLayout_wires_of_quantumWires eq)
  let low := CInputRef.storage cells.head.ref.toCStorageRef
  let offset := transport.liftInput source
  have middle : NativeBound gate (Scope.program frame wide physical lifted low offset)
      (axis gate (14 * width + 14) (54 * width - 57) (12 * width + 14)) := by
    unfold Scope.program
    apply scopedProgram gate
    intro final bank sep lift fresh2 eq2 ext path
    exact reduce gate physical (lifted.trans (quantumLayout_wires_of_quantumWires eq2))
      (lift.liftInput low) wide (Scope.bank bank sep).output frame (Scope.scratch bank)
      (lift.liftInput offset) path
  unfold Capacity.strictContinuation
  refine relax (seq (a := 1) ?_ middle) (by cases gate <;> simp [rowLimit, axis] <;> omega)
  exact events (fun _ => Nat.le_refl 1)

include wide in
lemma dyadic :
    NativeBound gate (Capacity.dyadicProgram frame physical same source)
      (rowLimit gate width) := by
  unfold Capacity.dyadicProgram
  apply scopedProgram gate
  intro inside cells distinct transport fresh eq extension path
  let lifted := same.trans (quantumLayout_wires_of_quantumWires eq)
  let offset := transport.liftInput source
  let outputs := (RecordBank.ofWorkspace cells distinct).output
  have actual : NativeBound gate (Capacity.Dyadic.code frame physical lifted offset outputs)
      (rowLimit gate width) := by
    rw [Capacity.Dyadic.capacity_dyadic_code_wide frame wide]
    have step := adder gate physical lifted offset frame.adderLayout wide outputs
    have toggle : NativeBound gate (Capacity.Dyadic.toggle frame physical lifted)
        (axis gate 1 0 0) := by
      cases gate <;> exact gates _ physical lifted frame.toggleFlagGates
    exact (toggle.seq (step.seq toggle)).relax (by cases gate <;> simp [rowLimit, axis] <;> omega)
  exact actual path

include wide in
/-- The width-only cap covers both dyadic and non-dyadic branches. -/
lemma capacity (selected : Capacity.Frame encoding width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    NativeBound gate (Capacity.program physical same selected modulus source)
      (rowLimit gate width) := by
  cases width with
  | zero => omega
  | succ width =>
      rw [Capacity.capacity_program_successor (oracles := .empty) (services := .empty)
        physical same selected modulus source, dite_eq_right (by omega : width + 1 ≠ 1)]
      exact branch gate _ (dyadic gate physical same source wide selected)
        (strict gate physical same source wide selected modulus)

open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
open ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked

private lemma filtered (events : List (Resource.Event Model)) :
    ResourcePool.count (model := Model) (.gate gate) (ResourcePool.ofList
      (Reduction.quantumEvents events)) =
      ResourcePool.count (model := Model) (.gate gate) (ResourcePool.ofList events) := by
  classical
  simp only [ResourcePool.count_ofList, Reduction.quantumEvents]
  induction events with
  | nil => rfl
  | cons event rest earlier => cases event <;> simp [List.count_cons, earlier]

/-- A producer with no quantum events preserves the child count on each path. -/
lemma unchanged {outer : Circuit Model ctx ctx true}
    {child : Circuit Model inner inner true}
    (bound : NativeBound gate child a) (part : outer.Path → child.Path)
    (sameEvents : ∀ path, Reduction.quantumEvents (outer.eventTrace path) =
      Reduction.quantumEvents (child.eventTrace (part path))) :
    NativeBound gate outer a := by
  intro path
  rw [Circuit.resourcePool, ← filtered gate, sameEvents, filtered gate]
  exact bound (part path)

include wide in
lemma accumulate (mul : MAU.Multiplication.Gidney.Measured.Layout encoding width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat) (room : count ≤ width) :
    NativeBound gate (MAC.prefixProgram mul physical same source modulus count room)
      (count * (rowLimit gate width)) := by
  induction count with
  | zero =>
      rw [Nat.zero_mul]
      exact fun _ => Nat.le_refl 0
  | succ count ih =>
      let selector : Fin width := ⟨count, by omega⟩
      have step : NativeBound gate (Row.program mul selector physical same source modulus)
          (rowLimit gate width) :=
        unchanged gate (capacity gate (ctx := Row.weightCtx ctx width) physical same
          (NativePower.wordRead (Row.weightCell ctx width)) wide (Row.frame mul selector)
          (Row.underWeight modulus width)) Prod.snd
          (Row.row_quantumEvents mul selector physical same source modulus)
      rw [Nat.succ_mul]
      exact (ih (by omega)).seq step

/-- Two full row scans and all three swap events per bit. -/
def powerLimit (gate : AlgorithmGate.Coordinate) (w : Nat) : Nat :=
  w * rowLimit gate w + (3 * w + w * rowLimit gate w)

variable (mul : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
  (positive : 2 ≤ width + 1)
  (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
  (modulusIn : CInputRef ctx (.unsignedWord (width + 2)))

include positive in
lemma mac :
    NativeBound gate (MAC.program (width := width + 1) physical same mul coefficient modulusIn)
      ((width + 1) * (rowLimit gate (width + 1))) :=
  accumulate gate physical same coefficient positive mul modulusIn _ le_rfl

include positive in
lemma negMac :
    NativeBound gate (Negative.program (width := width + 1) physical same mul coefficient modulusIn)
      ((width + 1) * (rowLimit gate (width + 1))) := by
  change NativeBound gate (Negative.positiveProgram (width := width + 1)
    mul physical same coefficient modulusIn) _
  have child := mac gate (ctx := Row.weightCtx ctx (width + 1)) physical
    (Power.scope_wires (width := width + 1) physical same) mul positive
    (NativePower.wordRead (Row.weightCell ctx (width + 1))) (Row.underWeight modulusIn (width + 1))
  exact unchanged gate child (fun path => path.2)
    (Negative.negative_positive_quantumEvents (width := width + 1)
      mul physical same coefficient modulusIn)

include positive in
lemma clean (inverse : CInputRef ctx (.unsignedWord (width + 1))) :
    NativeBound gate (Clean.positiveProgram mul physical same coefficient inverse modulusIn)
      (powerLimit gate (width + 1)) := by
  have first := mac gate physical same mul positive coefficient modulusIn
  have swap : NativeBound gate (Clean.swap mul physical same) (3 * (width + 1)) :=
    events (fun p => (Clean.clean_swap_count mul physical same p).le)
  have last := negMac gate physical same mul positive inverse modulusIn
  exact first.seq (swap.seq last)

include positive in
lemma prepared :
    NativeBound gate (Prepared.positiveProgram mul physical same coefficient modulusIn)
      (powerLimit gate (width + 1)) :=
  unchanged gate (clean gate (ctx := Prepared.preparedCtx ctx (width + 1)) physical
    (Prepared.prepared_wires physical same) mul positive
    (Prepared.under coefficient (width + 1)) (Prepared.under modulusIn (width + 1))
    (Native.decisionRead (Prepared.inverseCell ctx (width + 1)))) Prod.snd
    (Prepared.positive_quantumEvents mul physical same coefficient modulusIn)

include wide in
lemma power (selected : MAC.Frame encoding width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat) :
    NativeBound gate (Power.program physical same index selected source modulus)
      (powerLimit gate width) := by
  cases width with
  | zero => omega
  | succ width =>
      change NativeBound gate (Power.positiveProgram selected physical same source modulus index) _
      exact unchanged gate (prepared gate (ctx := Row.weightCtx ctx (width + 1)) physical
        (Power.scope_wires physical same) selected wide
        (NativePower.wordRead (Row.weightCell ctx (width + 1)))
        (Row.underWeight modulus (width + 1))) Prod.snd
        (Power.positive_quantumEvents selected physical same source modulus index)

end NativeBound

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
