/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources.Support
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Resources.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.MeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program.Unseed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit
import Lean.Elab.Tactic.Omega

/-! # Physical readouts of the actual six-query scoped chronology -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit
open Chain.Program (ChildBounds)

noncomputable section

private abbrev measurement (services : ClassicalOracleModel) :
    Resource.Event (Call.Control.model services) := .measurement (2 : ℕ+)

private abbrev measurements {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {allows : Bool} (code : Circuit (Call.Control.model services) ctx ctx allows)
    (path : code.Path) : Nat :=
  ResourcePool.count (measurement services) (code.resourcePool path)

private lemma placed_measurements {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (code : Circuit (Call.Control.model services) ctx ctx false) {amount : Nat}
    (count : ∀ path, measurements code path = amount)
    (path : (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) code).Path) :
    measurements (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) code)
      path = amount :=
  (congrArg (ResourcePool.count (measurement services))
    (Circuit.resourcePool_embed (allowAllocation := true)
      (ContextEmbedding.identity ctx) code path)).trans (count path)

private lemma unitary_measurements_zero {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum}
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) program).Path) :
    measurements (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) program) path = 0 :=
  StoredNative.NonNative.unitary_count_zero (measurement services)
    (fun _ impossible => nomatch impossible) (fun _ impossible => nomatch impossible) program path

private def measurementAmounts (capacity : Nat) : ChildBounds :=
  ⟨0, 0, fun _ => capacity, 0, 0, capacity, capacity, 0, 0, 0, 0⟩

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

private lemma seed_measurements_zero
    (path : (data.sharedChainSeedCode (services := services)).Path) :
    measurements (data.sharedChainSeedCode (services := services)) path = 0 := by
  let source := data.source
  let h := Sequence.digitH source.sameWires source.stream
    (source.highRemaining + source.lowWidth) source.bounded
  let seed : Circuit (Call.Control.model services) ctx ctx false :=
    .unitary (Seed.native data.physical)
  let digitH : Circuit (Call.Control.model services) ctx ctx false := .unitary h
  change measurements (seed.seq digitH) path = 0
  have joined := Circuit.resourcePool_count_seq seed digitH (measurement services) path
  exact joined.trans
    (congrArg₂ Nat.add (unitary_measurements_zero (Seed.native data.physical) path.1)
      (unitary_measurements_zero h path.2))

private lemma native_measurements_zero
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (path : (data.physical.native (services := services) program).Path) :
    measurements (data.physical.native (services := services) program) path = 0 :=
  Call.Sparse.OtherResources.native_zero (measurement services)
    (fun _ impossible => nomatch impossible) (fun _ impossible => nomatch impossible)
    data.physical program path

private lemma call_measurement_count (kind : Call.Kind)
    (path : (data.physical.code (services := services) kind).Path) :
    measurements (data.physical.code (services := services) kind) path = capacity :=
  (Call.Sparse.OtherResources.code_count (measurement services)
    (fun _ impossible => nomatch impossible) (fun _ impossible => nomatch impossible)
    data.physical kind path).trans (ite_eq_left rfl)

variable (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ index, (data.feedback.parity index).role = .workspace)

/-- The six real queries and two arithmetic calls count every measurement of the scoped chain. -/
lemma physicalScopedChain_measurement_count
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let code := data.physicalScopedChain wires roles services reflect
    ∀ path : code.Path, measurements code path = 8 * capacity := by
  intro code path
  let queries := data.physicalScopedQuery wires roles services
  let children := data.scopedChainChildrenWith queries (data.physical.native
    (services := services) reflect)
  let charge (child : Circuit (Call.Control.model services) ctx ctx true) (selected : child.Path) :=
    measurements child selected
  have liftedNative (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :=
    placed_measurements (data.physical.native (services := services) program)
      (native_measurements_zero data program)
  have accounted := Chain.Program.Children.circuit_pathCharge charge
    (fun first last chosen =>
      Circuit.resourcePool_count_seq first last (measurement services) chosen)
    children (measurementAmounts capacity)
    (placed_measurements _ (seed_measurements_zero data))
    (liftedNative data.unseedPointProgram)
    (fun index => data.physicalScopedQuery_measurement_count wires roles services index)
    (liftedNative (Enable.program capacity data.physical.stream data.physical.width
      data.physical.widthBound))
    (liftedNative (Enable.inverseProgram capacity data.physical.stream data.physical.width
      data.physical.widthBound))
    (placed_measurements _ (call_measurement_count data .division))
    (placed_measurements _ (call_measurement_count data .multiplication))
    (liftedNative (SubtractSquare.program data.physical))
    (liftedNative (Chain.Normal.program capacity))
    (liftedNative (Chain.Normal.inverseProgram capacity))
    (liftedNative reflect) path
  exact accounted.trans (by
    simp only [measurementAmounts, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    omega)

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
