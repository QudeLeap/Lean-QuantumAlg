/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Kernel
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.GateBounds
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Gates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Limits
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Time
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.NativeResources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Stream
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Operands
import Lean.Elab.Tactic.Omega

/-! # Scalar costs of the actual sparse fixed-prime query operands -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup GateSpec
open Arithmetic.Point.Window.Query.Sparse Arithmetic.Sparse.Horner
open Arithmetic.Point.Window.Query.Sparse.Source
open RuntimeTable.FixedInsertion

variable {w : Nat} {params : Arithmetic.Sparse.Parameters} (add : Charge)
  (cost : AdditionCost params add)

private def columnGateCount (exceptional : Bool) : AlgorithmGate.Coordinate → Nat
  | .toffoli => add .toffoli + (if exceptional then 2 else 0)
  | .cnot => add .cnot + (if exceptional then 0 else 2)
  | .singleQubit => add .singleQubit + (if exceptional then 4 else 0)

private def columnTimeCount (exceptional : Bool) : Nat :=
  duration add + (if exceptional then 6 else 2)

section

variable {Saved : Type} (saved : BinaryLabelEncoding Saved)

private lemma retained_addition_pool :
    ResourcePool.ofList ((operandAdditionGates params saved).map
      (GateSpec.event OracleModel.empty)) =
      (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionProgram
        params).eventCost := by
  unfold operandAdditionGates
  rw [GateSpec.map_event_prodLeft]
  exact (GateSpec.programList_eventCost _ _ _).symm

private lemma gate_event {Raw : Type} {layout : BinaryLabelEncoding Raw} (gate : GateSpec layout) :
    gate.event .empty = .gate (model := .quantum AlgorithmGate.model .empty)
      (match gate with
      | .x _ => .singleQubit
      | .cnot _ _ _ => .cnot
      | .toffoli _ _ _ _ _ _ => .toffoli) := by
  cases gate <;> rfl

include cost in
private lemma ordinary_gate_count (selected : EncodedBit saved)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Native.program params saved selected).eventCost =
        columnGateCount add false coordinate := by
  unfold Native.program Native.gates
  rw [GateSpec.programList_eventCost, List.map_append, List.map_append,
    ResourcePool.ofList_append, ResourcePool.ofList_append, retained_addition_pool]
  rw [ResourcePool.count_add, ResourcePool.count_add, cost coordinate]
  cases coordinate <;> simp [columnGateCount, Native.selectorCopy, gate_event]; omega

include cost in
private lemma exceptional_gate_count (selected normal : EncodedBit saved)
    (separate : selected.wire ≠ normal.wire) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Native.Exceptional.program params saved selected normal
        separate).eventCost = columnGateCount add true coordinate := by
  unfold Native.Exceptional.program Native.Exceptional.gates
  rw [GateSpec.programList_eventCost, List.map_append, List.map_append,
    ResourcePool.ofList_append, ResourcePool.ofList_append, retained_addition_pool]
  rw [ResourcePool.count_add, ResourcePool.count_add, cost coordinate]
  cases coordinate <;>
    simp [columnGateCount, Native.Exceptional.guard, negativeConjunction, gate_event] <;> omega

private lemma serial_time_is_total {Raw : Type} {layout : BinaryLabelEncoding Raw}
    (gates : List (GateSpec layout)) :
    (GateSpec.programList (QubitLayout.canonical layout.width) .empty
      gates).evaluatedEventDepth Resource.Event.quantumDuration =
      GateSpec.primitiveEventCount (GateSpec.programList (QubitLayout.canonical layout.width)
        .empty gates) :=
  (GateSpec.programList_quantumTime (QubitLayout.canonical layout.width) .empty gates).trans
    (GateSpec.primitiveEventCount_programList (QubitLayout.canonical layout.width)
      .empty gates).symm

include cost in
private lemma ordinary_time_count (selected : EncodedBit saved) :
    (Native.program params saved selected).evaluatedEventDepth
      Resource.Event.quantumDuration = columnTimeCount add false := by
  have actual := serial_time_is_total (Native.gates params saved selected)
  have x := ordinary_gate_count add cost saved selected .singleQubit
  have c := ordinary_gate_count add cost saved selected .cnot
  have t := ordinary_gate_count add cost saved selected .toffoli
  have total := congrArg₂ (· + ·) (congrArg₂ (· + ·) x c) t
  have numeric : columnGateCount add false .singleQubit + columnGateCount add false .cnot +
      columnGateCount add false .toffoli = columnTimeCount add false := by
    unfold columnGateCount columnTimeCount duration
    simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    omega
  exact actual.trans (total.trans numeric)

include cost in
private lemma exceptional_time_count (selected normal : EncodedBit saved)
    (separate : selected.wire ≠ normal.wire) :
    (Native.Exceptional.program params saved selected normal separate
      ).evaluatedEventDepth Resource.Event.quantumDuration = columnTimeCount add true := by
  have actual := serial_time_is_total (Native.Exceptional.gates params saved
    selected normal separate)
  have x := exceptional_gate_count add cost saved selected normal separate .singleQubit
  have c := exceptional_gate_count add cost saved selected normal separate .cnot
  have t := exceptional_gate_count add cost saved selected normal separate .toffoli
  have total := congrArg₂ (· + ·) (congrArg₂ (· + ·) x c) t
  have numeric : columnGateCount add true .singleQubit + columnGateCount add true .cnot +
      columnGateCount add true .toffoli = columnTimeCount add true := by
    unfold columnGateCount columnTimeCount duration
    simp only [↓reduceIte, Nat.add_zero]
    omega
  exact actual.trans (total.trans numeric)

end

def scopedEnableGateCount (width : Nat) : AlgorithmGate.Coordinate → Nat
  | .toffoli => if width = 0 then 0 else Word.OneDirtyLayout.gateCount (width + 1)
  | .cnot => if width = 0 then 1 else 0
  | .singleQubit => 2 * (width + 1) + 1

def scopedEnableTime (width : Nat) : Nat :=
  2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 1

private lemma scoped_enable_count (w : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Arithmetic.Point.Window.Enable.program w stream width bounded).eventCost =
        scopedEnableGateCount width coordinate := by
  cases width with
  | zero =>
    have counts := Arithmetic.Point.Window.Enable.single_native_counts w stream
    cases coordinate with
    | toffoli => exact counts.1
    | cnot => exact counts.2.1
    | singleQubit => exact counts.2.2
  | succ width =>
    have counts := Arithmetic.Point.Window.Enable.program_native_counts w stream (width + 1)
      bounded (Nat.succ_pos _)
    cases coordinate with
    | toffoli => exact counts.1
    | cnot => exact counts.2.1
    | singleQubit => exact counts.2.2

private abbrev NativePool := ResourcePool (.quantum AlgorithmGate.model .empty)

private lemma point_place_count {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (layout : FullPlacement source target)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical source.width).toQuantum)
    (focus : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
      (layout.place body).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
        body.eventCost := by
  have pool : (layout.place body).eventCost = body.eventCost :=
    UnitaryCircuit.placeAt_eventCost _ _ _ _ body
  exact congrArg (fun events : NativePool =>
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus) events) pool

private abbrev NativeDuration :=
  Resource.Event.quantumDuration (model := .quantum AlgorithmGate.model .empty)

include cost in
private lemma placed_ordinary_count
    (within : Arithmetic.Sparse.width params ≤ w)
    (ports : Arithmetic.Point.PortAssignment) (focus : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
      (ordinary params within ports).eventCost = columnGateCount add false focus :=
  let saved := savedEncoding params within ports
  let active := enable params within ports
  let native := Native.program params saved active
  (point_place_count (Arithmetic.Point.Placement.layout within ports) native focus).trans
    (ordinary_gate_count add cost saved active focus)

include cost in
private lemma placed_exceptional_count
    (within : Arithmetic.Sparse.width params ≤ w)
    (ports : Arithmetic.Point.PortAssignment) (focus : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
      (exceptional params within ports).eventCost = columnGateCount add true focus :=
  let saved := savedEncoding params within ports
  let active := enable params within ports
  let normal := normal params within ports
  let separate := enable_normal_ne params within ports
  let native := Native.Exceptional.program params saved active normal separate
  (point_place_count (Arithmetic.Point.Placement.layout within ports) native focus).trans
    (exceptional_gate_count add cost saved active normal separate focus)

include cost in
private lemma placed_ordinary_time
    (within : Arithmetic.Sparse.width params ≤ w)
    (ports : Arithmetic.Point.PortAssignment) :
    (ordinary params within ports).evaluatedEventDepth NativeDuration =
      columnTimeCount add false :=
  let saved := savedEncoding params within ports
  let active := enable params within ports
  let native := Native.program params saved active
  ((Arithmetic.Point.Placement.layout within ports).place_evaluatedEventDepth native
    NativeDuration).trans (ordinary_time_count add cost saved active)

include cost in
private lemma placed_exceptional_time
    (within : Arithmetic.Sparse.width params ≤ w)
    (ports : Arithmetic.Point.PortAssignment) :
    (exceptional params within ports).evaluatedEventDepth NativeDuration =
      columnTimeCount add true :=
  let saved := savedEncoding params within ports
  let active := enable params within ports
  let normal := normal params within ports
  let separate := enable_normal_ne params within ports
  let native := Native.Exceptional.program params saved active normal separate
  ((Arithmetic.Point.Placement.layout within ports).place_evaluatedEventDepth native
    NativeDuration).trans (exceptional_time_count add cost saved active normal separate)

private abbrev pointColumn (within : Arithmetic.Sparse.width params ≤ w)
    (occurrence : Fin 6) :=
  (backend params within).pointBody occurrence

include cost in
private lemma point_column_count
    (within : Arithmetic.Sparse.width params ≤ w)
    (occurrence : Fin 6) (focus : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
      (pointColumn (params := params) within occurrence).eventCost =
        columnGateCount add (decide (occurrence.val = 3)) focus := by
  let ports := Arithmetic.Point.Window.QueryColumns.assignment occurrence
  unfold pointColumn Arithmetic.Point.Window.QueryColumns.Backend.pointBody
  by_cases selected : occurrence.val = 3
  · rw [ite_eq_left selected, decide_eq_true selected]
    exact placed_exceptional_count add cost within ports focus
  · rw [ite_eq_right selected, decide_eq_false selected]
    exact placed_ordinary_count add cost within ports focus

include cost in
private lemma point_column_time
    (within : Arithmetic.Sparse.width params ≤ w) (occurrence : Fin 6) :
    (pointColumn (params := params) within occurrence).evaluatedEventDepth NativeDuration =
      columnTimeCount add (decide (occurrence.val = 3)) := by
  let ports := Arithmetic.Point.Window.QueryColumns.assignment occurrence
  unfold pointColumn Arithmetic.Point.Window.QueryColumns.Backend.pointBody
  by_cases selected : occurrence.val = 3
  · rw [ite_eq_left selected, decide_eq_true selected]
    exact placed_exceptional_time add cost within ports
  · rw [ite_eq_right selected, decide_eq_false selected]
    exact placed_ordinary_time add cost within ports

private lemma window_place_cost (stream : Fin 2)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Arithmetic.Point.Frame.encoding w).width).toQuantum) :
    (Arithmetic.Point.Window.program w stream body).eventCost = body.eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, Arithmetic.Point.Window.program_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]

private def scopedQueryArithmeticGateCount (width : Nat) (occurrence : Fin 6)
    (focus : AlgorithmGate.Coordinate) : Nat :=
  scopedEnableGateCount width focus +
    (columnGateCount add (decide (occurrence.val = 3)) focus + scopedEnableGateCount width focus)

private def scopedQueryArithmeticTime (width : Nat) (occurrence : Fin 6) : Nat :=
  scopedEnableTime width +
    (columnTimeCount add (decide (occurrence.val = 3)) + scopedEnableTime width)

include cost in
private lemma scoped_arithmetic_gateCount {ctx : RuntimeCtx .quantum} (source : Inputs w ctx)
    (within : Arithmetic.Sparse.width params ≤ w) (occurrence : Fin 6)
    (focus : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
      (source.body params within occurrence).eventCost =
        scopedQueryArithmeticGateCount add (source.highRemaining + source.lowWidth)
          occurrence focus := by
  let width := source.highRemaining + source.lowWidth
  let enable := Arithmetic.Point.Window.Enable.program w source.stream width source.bounded
  let clear := Arithmetic.Point.Window.Enable.inverseProgram w source.stream width source.bounded
  let placed := Arithmetic.Point.Window.program w source.stream
    (pointColumn (params := params) within occurrence)
  unfold Inputs.body nativeAt
  rw [unitaryOfEqualWires_cost]
  change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
    (enable.seq (placed.seq clear)).eventCost = _
  simp only [UnitaryCircuit.seq_eventCost, ResourcePool.count_add]
  have placeCost : placed.eventCost =
      (pointColumn (params := params) within occurrence).eventCost :=
    window_place_cost source.stream _
  unfold scopedQueryArithmeticGateCount
  rw [placeCost, Arithmetic.Point.Window.Enable.inverseProgram_count,
    scoped_enable_count w, point_column_count add cost]

include cost in
private lemma scoped_arithmetic_time {ctx : RuntimeCtx .quantum} (source : Inputs w ctx)
    (within : Arithmetic.Sparse.width params ≤ w) (occurrence : Fin 6) :
    (source.body params within occurrence).evaluatedEventDepth
      Resource.Event.quantumDuration =
        scopedQueryArithmeticTime add (source.highRemaining + source.lowWidth) occurrence := by
  let width := source.highRemaining + source.lowWidth
  let enable := Arithmetic.Point.Window.Enable.program w source.stream width source.bounded
  let clear := Arithmetic.Point.Window.Enable.inverseProgram w source.stream width source.bounded
  let placed := Arithmetic.Point.Window.program w source.stream
    (pointColumn (params := params) within occurrence)
  unfold Inputs.body nativeAt UnitaryCircuit.evaluatedEventDepth
  rw [unitaryOfEqualWires_depth, ← UnitaryCircuit.evaluatedEventDepth]
  change (enable.seq (placed.seq clear)).evaluatedEventDepth Resource.Event.quantumDuration = _
  simp only [UnitaryCircuit.evaluatedEventDepth_seq]
  have placeTime : placed.evaluatedEventDepth Resource.Event.quantumDuration =
      (pointColumn (params := params) within occurrence).evaluatedEventDepth
        Resource.Event.quantumDuration :=
    Arithmetic.Point.Window.program_quantumTime w source.stream _
  unfold scopedQueryArithmeticTime scopedEnableTime
  rw [placeTime, Arithmetic.Point.Window.Enable.program_quantumTime,
    Arithmetic.Point.Window.Enable.inverseProgram_quantumTime, point_column_time add cost]

/-- Original closed loading and arithmetic charges at one physical query occurrence. -/
def scopedQueryGateLimit (w : Nat) (add : Charge) (high low : Nat) (occurrence : Fin 6)
    (focus : AlgorithmGate.Coordinate) : Nat :=
  cycleGateLimit w high low focus + scopedQueryArithmeticGateCount add (high + low)
    occurrence focus

/-- Original closed selector height and serial arithmetic charges at one query occurrence. -/
def scopedQueryTimeLimit (w : Nat) (add : Charge) (high low : Nat) (occurrence : Fin 6) : Nat :=
  loadTime (high + low) (Nat.clog 2 w) +
    (scopedQueryArithmeticTime add (high + low) occurrence + unlookupTime high low)

private lemma add_query_gate_components {load arithmetic restore cycle body : Nat}
    (nativeCount : arithmetic = body) (cycleCount : load + restore = cycle) :
    load + (arithmetic + restore) = cycle + body := by
  omega

include cost in
/-- The real query's scalar gate allowance equals the closed width-based formula. -/
lemma scopedQuery_gateEnvelope_eq {ctx : RuntimeCtx .quantum}
    (source : Inputs w ctx) (within : Arithmetic.Sparse.width params ≤ w)
    (services : ClassicalOracleModel) (occurrence : Fin 6) (focus : AlgorithmGate.Coordinate) :
    RuntimeTable.FixedLookup.gateLimit (source.highRemaining + source.lowWidth) w focus +
      (ResourcePool.count (model := Arithmetic.Point.Call.Control.model services) (.gate focus)
        ((source.body params within occurrence).eventCost
          BitWord.model services) +
        unlookupGateLimit (wordWidth := w) (lowWidth := source.lowWidth)
          (highRemaining := source.highRemaining) (services := services) focus) =
      scopedQueryGateLimit w add source.highRemaining source.lowWidth occurrence focus := by
  let native := source.body params within occurrence
  have pure := UnitaryCircuit.unitaryCircuit_event_count_classical_context native BitWord.model
    services (.gate focus)
  have arithmetic :=
    pure.trans (scoped_arithmetic_gateCount add cost source within occurrence focus)
  have cycle := scoped_cycle_gate_limit services w source.highRemaining source.lowWidth focus
  exact add_query_gate_components arithmetic cycle

include cost in
/-- The real selector uses the word-dependent height and the same placed arithmetic duration. -/
lemma scopedQuery_timeEnvelope_eq {ctx : RuntimeCtx .quantum}
    (source : Inputs w ctx) (within : Arithmetic.Sparse.width params ≤ w)
    (occurrence : Fin 6) :
    loadTime (source.highRemaining + source.lowWidth) (source.parameters occurrence).height +
      ((source.body params within occurrence).evaluatedEventDepth
          Resource.Event.quantumDuration + unlookupTime source.highRemaining source.lowWidth) =
      scopedQueryTimeLimit w add source.highRemaining source.lowWidth occurrence := by
  have height : (source.parameters occurrence).height = Nat.clog 2 w := rfl
  unfold scopedQueryTimeLimit
  rw [height, scoped_arithmetic_time add cost]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
