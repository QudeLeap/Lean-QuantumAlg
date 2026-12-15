/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.GateBounds
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Resources.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Gates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Time
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.NativeResources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program.Unseed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs

/-! # Pathwise native gates and quantum time of the actual six-query chain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit EncodedBit.WindowLookup
open Chain.Program (ChildBounds)

noncomputable section

private abbrev gateCount {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {alloc : Bool} (focus : AlgorithmGate.Coordinate)
    (code : Circuit (Call.Control.model services) ctx ctx alloc) (path : code.Path) : Nat :=
  ResourcePool.count (model := Call.Control.model services) (.gate focus) (code.resourcePool path)

private abbrev unitaryGateCount {count : Nat} {layout : QuantumLayout count}
    (focus : AlgorithmGate.Coordinate)
    (program : UnitaryCircuit AlgorithmGate.model .empty layout) : Nat :=
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus) program.eventCost

private lemma unitary_gateCount {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (focus : AlgorithmGate.Coordinate)
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) program).Path) :
    gateCount focus (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) program) path = unitaryGateCount focus program := by
  change ResourcePool.count (model := Call.Control.model services) (.gate focus)
    (ResourcePool.ofList (program.eventTrace BitWord.model services)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost program BitWord.model services]
  exact UnitaryCircuit.unitaryCircuit_event_count_classical_context
    program BitWord.model services (.gate focus)

private lemma unitary_quantumTime {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) program).Path) :
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) program).quantumTime path =
        program.evaluatedEventDepth Resource.Event.quantumDuration :=
  UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context program BitWord.model services

private lemma placed_gateCount_le {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (focus : AlgorithmGate.Coordinate) (child : Circuit (Call.Control.model services) ctx ctx false)
    {amount : Nat} (bound : ∀ path, gateCount focus child path ≤ amount)
    (path : (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) child).Path) :
    gateCount focus (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
      child) path ≤ amount :=
  (congrArg (ResourcePool.count (model := Call.Control.model services) (.gate focus))
    (Circuit.resourcePool_embed (allowAllocation := true)
      (ContextEmbedding.identity ctx) child path)).trans_le (bound path)

private lemma placed_quantumTime_le {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (child : Circuit (Call.Control.model services) ctx ctx false)
    {amount : Nat} (bound : ∀ path, child.quantumTime path ≤ amount)
    (path : (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) child).Path) :
    (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) child).quantumTime
      path ≤ amount :=
  (Circuit.quantumTime_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) child path).trans_le (bound path)

private def chainLimit (bounds : ChildBounds) : Nat :=
  bounds.seed + bounds.unseed + bounds.query 0 + bounds.query 1 + bounds.query 2 +
    bounds.query 3 + bounds.query 4 + bounds.query 5 + 3 * bounds.enable +
    3 * bounds.clearEnable + bounds.division + bounds.multiplication + bounds.subtractSquare +
    bounds.normal + bounds.clearNormal + bounds.reflect

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

private def digitHadamard :=
  Sequence.digitH data.source.sameWires data.source.stream
    (data.source.highRemaining + data.source.lowWidth) data.source.bounded

private lemma seed_gateCount {services : ClassicalOracleModel}
    (focus : AlgorithmGate.Coordinate)
    (path : (data.sharedChainSeedCode (services := services)).Path) :
    gateCount focus (data.sharedChainSeedCode (services := services)) path =
      unitaryGateCount focus (Seed.native data.physical) +
        unitaryGateCount focus (digitHadamard data) := by
  let seed : Circuit (Call.Control.model services) ctx ctx false :=
    .unitary (Seed.native data.physical)
  let hadamard : Circuit (Call.Control.model services) ctx ctx false :=
    .unitary (digitHadamard data)
  change gateCount focus (seed.seq hadamard) path = _
  exact (Circuit.resourcePool_count_seq seed hadamard (.gate focus) path).trans
    (congrArg₂ Nat.add (unitary_gateCount focus (Seed.native data.physical) path.1)
      (unitary_gateCount focus (digitHadamard data) path.2))

private lemma seed_quantumTime {services : ClassicalOracleModel}
    (path : (data.sharedChainSeedCode (services := services)).Path) :
    (data.sharedChainSeedCode (services := services)).quantumTime path =
      (Seed.native data.physical).evaluatedEventDepth Resource.Event.quantumDuration +
        (digitHadamard data).evaluatedEventDepth Resource.Event.quantumDuration := by
  let seed : Circuit (Call.Control.model services) ctx ctx false :=
    .unitary (Seed.native data.physical)
  let hadamard : Circuit (Call.Control.model services) ctx ctx false :=
    .unitary (digitHadamard data)
  change (seed.seq hadamard).quantumTime path = _
  exact (Circuit.quantumTime_seq seed hadamard path.1 path.2).trans
    (congrArg₂ Nat.add (unitary_quantumTime (Seed.native data.physical) path.1)
      (unitary_quantumTime (digitHadamard data) path.2))

private def gateBounds (services : ClassicalOracleModel)
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (focus : AlgorithmGate.Coordinate) : ChildBounds where
  seed := unitaryGateCount focus (Seed.native data.physical) +
    unitaryGateCount focus (digitHadamard data)
  unseed := unitaryGateCount focus data.unseedPointProgram
  query := fun occurrence =>
    let arithmetic := data.source.body params data.physical.within occurrence
    RuntimeTable.FixedLookup.gateLimit (highRemaining + lowWidth) capacity focus +
      (ResourcePool.count (model := Call.Control.model services) (.gate focus)
        (arithmetic.eventCost BitWord.model services) +
        RuntimeTable.FixedInsertion.unlookupGateLimit (wordWidth := capacity)
          (lowWidth := lowWidth) (highRemaining := highRemaining) (services := services) focus)
  enable := unitaryGateCount focus (Enable.program capacity data.physical.stream
    data.physical.width data.physical.widthBound)
  clearEnable := unitaryGateCount focus (Enable.inverseProgram capacity data.physical.stream
    data.physical.width data.physical.widthBound)
  division := Call.Sparse.Parameters.NativeResources.bound data.physical .division focus
  multiplication := Call.Sparse.Parameters.NativeResources.bound data.physical .multiplication focus
  subtractSquare := unitaryGateCount focus (SubtractSquare.program data.physical)
  normal := unitaryGateCount focus (Chain.Normal.program capacity)
  clearNormal := unitaryGateCount focus (Chain.Normal.inverseProgram capacity)
  reflect := unitaryGateCount focus reflect

private def timeBounds
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) : ChildBounds where
  seed := (Seed.native data.physical).evaluatedEventDepth Resource.Event.quantumDuration +
    (digitHadamard data).evaluatedEventDepth Resource.Event.quantumDuration
  unseed := data.unseedPointProgram.evaluatedEventDepth Resource.Event.quantumDuration
  query := fun occurrence =>
    let input := data.source.parameters occurrence
    let arithmetic := data.source.body params data.physical.within occurrence
    RuntimeTable.FixedInsertion.loadTime (highRemaining + lowWidth) input.height +
      (arithmetic.evaluatedEventDepth Resource.Event.quantumDuration +
        RuntimeTable.FixedInsertion.unlookupTime highRemaining lowWidth)
  enable := (Enable.program capacity data.physical.stream data.physical.width
    data.physical.widthBound).evaluatedEventDepth Resource.Event.quantumDuration
  clearEnable := (Enable.inverseProgram capacity data.physical.stream data.physical.width
    data.physical.widthBound).evaluatedEventDepth Resource.Event.quantumDuration
  division := Call.Sparse.Parameters.NativeResources.timeBound data.physical .division
  multiplication := Call.Sparse.Parameters.NativeResources.timeBound data.physical .multiplication
  subtractSquare :=
    (SubtractSquare.program data.physical).evaluatedEventDepth Resource.Event.quantumDuration
  normal := (Chain.Normal.program capacity).evaluatedEventDepth Resource.Event.quantumDuration
  clearNormal :=
    (Chain.Normal.inverseProgram capacity).evaluatedEventDepth Resource.Event.quantumDuration
  reflect := reflect.evaluatedEventDepth Resource.Event.quantumDuration

/-- The gate ceiling sums the native child costs and the six scoped query bounds. -/
def physicalScopedChainGateLimit (services : ClassicalOracleModel)
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (focus : AlgorithmGate.Coordinate) : Nat :=
  chainLimit (gateBounds data services reflect focus)

/-- The time ceiling sums real serial child durations and the scoped query time bounds. -/
def physicalScopedChainTimeLimit
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) : Nat :=
  chainLimit (timeBounds data reflect)

variable (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ index, (data.feedback.parity index).role = .workspace)
  (services : ClassicalOracleModel)

attribute [local irreducible] Circuit.resourcePool UnitaryCircuit.eventCost

private abbrev NativeGateLaw {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (focus : AlgorithmGate.Coordinate) (code : Circuit (Call.Control.model services) ctx ctx true)
    (limit : Nat) : Prop :=
  ∀ path, gateCount focus code path ≤ limit

private def scopedResourceChildren
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :=
  data.scopedChainChildrenWith (data.physicalScopedQuery wires roles services)
    (data.physical.native (services := services) reflect)

private lemma nativeGate (focus : AlgorithmGate.Coordinate)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    NativeGateLaw focus (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
      (data.physical.native (services := services) program)) (unitaryGateCount focus program) :=
  placed_gateCount_le focus (data.physical.native (services := services) program)
    (fun path => (Call.Sparse.Parameters.NativeResources.native_count
      data.physical program focus path).le)

private lemma callGate (focus : AlgorithmGate.Coordinate) (kind : Call.Kind) :
    NativeGateLaw focus (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
      (data.physical.code (services := services) kind))
      (Call.Sparse.Parameters.NativeResources.bound data.physical kind focus) :=
  placed_gateCount_le focus (data.physical.code (services := services) kind)
    (Call.Sparse.Parameters.NativeResources.code_count_le data.physical kind focus)

private lemma scopedSeedAndQueries
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (focus : AlgorithmGate.Coordinate) :
    let children := scopedResourceChildren data wires roles services reflect
    let bounds := gateBounds data services reflect focus
    NativeGateLaw focus children.seed bounds.seed ∧
    NativeGateLaw focus children.unseed bounds.unseed ∧
    (∀ index, NativeGateLaw focus (children.query index) (bounds.query index)) := by
  refine ⟨?_, ?_, ?_⟩
  · have accounted := placed_gateCount_le focus (data.sharedChainSeedCode (services := services))
      (fun selected => (seed_gateCount data (services := services) focus selected).le)
    exact accounted
  · have accounted := nativeGate data services focus data.unseedPointProgram
    exact accounted
  · have accounted (index : Fin 6) :=
      data.physicalScopedQuery_gateCount_le wires roles services index focus
    exact accounted

private lemma scopedEnableAndCalls
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (focus : AlgorithmGate.Coordinate) :
    let children := scopedResourceChildren data wires roles services reflect
    let bounds := gateBounds data services reflect focus
    NativeGateLaw focus children.enable bounds.enable ∧
    NativeGateLaw focus children.clearEnable bounds.clearEnable ∧
    NativeGateLaw focus children.division bounds.division ∧
    NativeGateLaw focus children.multiplication bounds.multiplication := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have accounted := nativeGate data services focus (Enable.program capacity data.physical.stream
      data.physical.width data.physical.widthBound)
    exact accounted
  · have accounted := nativeGate data services focus
      (Enable.inverseProgram capacity data.physical.stream data.physical.width
        data.physical.widthBound)
    exact accounted
  · have accounted := callGate data services focus .division
    exact accounted
  · have accounted := callGate data services focus .multiplication
    exact accounted

private lemma scopedNativeFinish
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (focus : AlgorithmGate.Coordinate) :
    let children := scopedResourceChildren data wires roles services reflect
    let bounds := gateBounds data services reflect focus
    NativeGateLaw focus children.subtractSquare bounds.subtractSquare ∧
    NativeGateLaw focus children.normal bounds.normal ∧
    NativeGateLaw focus children.clearNormal bounds.clearNormal ∧
    NativeGateLaw focus children.reflect bounds.reflect := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have accounted := nativeGate data services focus (SubtractSquare.program data.physical)
    exact accounted
  · have accounted := nativeGate data services focus (Chain.Normal.program capacity)
    exact accounted
  · have accounted := nativeGate data services focus (Chain.Normal.inverseProgram capacity)
    exact accounted
  · have accounted := nativeGate data services focus reflect
    exact accounted

/-- Every complete path of the same scoped chain satisfies its native-coordinate bound. -/
lemma physicalScopedChain_gateCount_le
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (focus : AlgorithmGate.Coordinate) :
    let code := data.physicalScopedChain wires roles services reflect
    ∀ path : code.Path,
      gateCount focus code path ≤ physicalScopedChainGateLimit data services reflect focus := by
  intro code path
  let children := scopedResourceChildren data wires roles services reflect
  let bounds := gateBounds data services reflect focus
  let charge (child : Circuit (Call.Control.model services) ctx ctx true) (selected : child.Path) :=
    gateCount focus child selected
  have beginning := scopedSeedAndQueries data wires roles services reflect focus
  have middle := scopedEnableAndCalls data wires roles services reflect focus
  have ending := scopedNativeFinish data wires roles services reflect focus
  change charge children.circuit path ≤ chainLimit bounds
  exact Chain.Program.Children.circuit_pathBound charge
    (fun first second selected =>
      Circuit.resourcePool_count_seq first second (.gate focus) selected)
    children bounds beginning.1 beginning.2.1 beginning.2.2 middle.1 middle.2.1
    middle.2.2.1 middle.2.2.2 ending.1 ending.2.1 ending.2.2.1 ending.2.2.2 path

/-- Every complete path of the same scoped chain satisfies its serial time bound. -/
lemma physicalScopedChain_quantumTime_le
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let code := data.physicalScopedChain wires roles services reflect
    ∀ path : code.Path, code.quantumTime path ≤ physicalScopedChainTimeLimit data reflect := by
  intro code path
  let children := data.scopedChainChildrenWith (data.physicalScopedQuery wires roles services)
    (data.physical.native (services := services) reflect)
  let charge (child : Circuit (Call.Control.model services) ctx ctx true) (selected : child.Path) :=
    child.quantumTime selected
  have placedNative (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :=
    placed_quantumTime_le (data.physical.native (services := services) program)
      (fun selected => (Call.Sparse.Parameters.NativeResources.native_time data.physical program
        selected).le)
  have placedCall (kind : Call.Kind) :=
    placed_quantumTime_le (data.physical.code (services := services) kind)
      (Call.Sparse.Parameters.NativeResources.code_time_le data.physical kind)
  exact Chain.Program.Children.circuit_pathBound charge
    (fun first second selected => Circuit.quantumTime_seq first second selected.1 selected.2)
    children (timeBounds data reflect)
    (placed_quantumTime_le _ (fun selected => (seed_quantumTime data selected).le))
    (placedNative data.unseedPointProgram)
    (fun index => data.physicalScopedQuery_quantumTime_le wires roles services index)
    (placedNative (Enable.program capacity data.physical.stream data.physical.width
      data.physical.widthBound))
    (placedNative (Enable.inverseProgram capacity data.physical.stream data.physical.width
      data.physical.widthBound))
    (placedCall .division) (placedCall .multiplication)
    (placedNative (SubtractSquare.program data.physical))
    (placedNative (Chain.Normal.program capacity))
    (placedNative (Chain.Normal.inverseProgram capacity)) (placedNative reflect) path

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
