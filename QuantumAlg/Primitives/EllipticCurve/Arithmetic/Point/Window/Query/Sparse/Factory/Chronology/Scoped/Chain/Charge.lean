/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program.Unseed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit
import Lean.Elab.Tactic.Omega

/-! # Additive charges along the six measured queries and two sparse arithmetic calls -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit
open Chain.Program (ChildBounds)

noncomputable section

private def operationBounds (perCall perQuery : Nat) : ChildBounds :=
  ⟨0, 0, fun _ => perQuery, 0, 0, perCall, perCall, 0, 0, 0, 0⟩

private def Within {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (metric : (c : Circuit model ctx ctx) → c.Path → Nat)
    (child : Circuit model ctx ctx) (limit : Nat) : Prop :=
  ∀ p, metric child p ≤ limit

private lemma measured_bound {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (metric : (c : Circuit model ctx ctx) → c.Path → Nat)
    (additive : ∀ a b (path : (Circuit.seq a b).Path),
      metric (a.seq b) path = metric a path.1 + metric b path.2)
    (c : Chain.Program.Children model ctx true) (perCall perQuery : Nat)
    (seed : Within metric c.seed 0) (unseed : Within metric c.unseed 0)
    (query : ∀ i, Within metric (c.query i) perQuery)
    (enable : Within metric c.enable 0) (clearEnable : Within metric c.clearEnable 0)
    (division : Within metric c.division perCall)
    (multiplication : Within metric c.multiplication perCall)
    (subtractSquare : Within metric c.subtractSquare 0)
    (normal : Within metric c.normal 0) (clearNormal : Within metric c.clearNormal 0)
    (reflect : Within metric c.reflect 0)
    (path : c.circuit.Path) : metric c.circuit path ≤ 6 * perQuery + 2 * perCall := by
  have measured := Chain.Program.Children.circuit_pathBound metric additive c
    (operationBounds perCall perQuery) seed unseed query enable clearEnable division
    multiplication subtractSquare normal clearNormal reflect path
  refine measured.trans ?_
  simp only [operationBounds, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  omega

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

variable (charge : ResourcePool (Call.Control.model services) → Nat)

private def actual (c : Circuit (Call.Control.model services) ctx ctx) (p : c.Path) : Nat :=
  charge (c.resourcePool p)

private lemma placed_bound
    (code : Circuit (Call.Control.model services) ctx ctx false) {limit : Nat}
    (bound : ∀ path, charge (code.resourcePool path) ≤ limit)
    : Within (actual charge) (Circuit.embed (ContextEmbedding.identity ctx) code) limit := by
  intro path
  unfold actual
  exact (congrArg charge (Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) code path)).trans_le (bound path)

private lemma charge_seq {allocate : Bool} (plus : ∀ a b, charge (a + b) = charge a + charge b)
    (first last : Circuit (Call.Control.model services) ctx ctx allocate)
    (path : (first.seq last).Path) :
    charge ((first.seq last).resourcePool path) =
      charge (first.resourcePool path.1) + charge (last.resourcePool path.2) := by
  rw [← plus]
  exact congrArg charge (ResourcePool.ofList_append (first.eventTrace path.1)
    (last.eventTrace path.2))

attribute [local irreducible] Circuit.resourcePool

private lemma seed_bound
    (plus : ∀ a b, charge (a + b) = charge a + charge b)
    (pure : ∀ body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout,
      let circuit : Circuit (Call.Control.model services) ctx ctx false := .unitary body
      ∀ path, charge (circuit.resourcePool path) ≤ 0)
    (p : (data.sharedChainSeedCode (services := services)).Path) :
      charge ((data.sharedChainSeedCode (services := services)).resourcePool p) ≤ 0 := by
    let source := data.source
    let h := Sequence.digitH source.sameWires source.stream
      (source.highRemaining + source.lowWidth) source.bounded
    let seed : Circuit (Call.Control.model services) ctx ctx false :=
      .unitary (Seed.native data.physical)
    let digitH : Circuit (Call.Control.model services) ctx ctx false := .unitary h
    change charge ((seed.seq digitH).resourcePool p) ≤ 0
    exact (charge_seq charge plus seed digitH p).le.trans
      (Nat.add_le_add (pure (Seed.native data.physical) p.1) (pure h p.2))

private lemma native_charge
    (pure : ∀ body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout,
      let circuit : Circuit (Call.Control.model services) ctx ctx false := .unitary body
      ∀ path, charge (circuit.resourcePool path) ≤ 0)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (path : (data.physical.native (services := services) program).Path) :
    charge ((data.physical.native (services := services) program).resourcePool path) ≤ 0 := by
  unfold Call.Sparse.Parameters.native MeasuredUncompute.Recompute.Hybrid.Native.native at path ⊢
  exact pure _ path

/-- A single chronology for all additive costs that vanish on native unitary operations. -/
lemma scopedChildren_charge_le
    (queries : Fin 6 → Circuit (Call.Control.model services) ctx ctx true)
    (plus : ∀ a b, charge (a + b) = charge a + charge b)
    (pure : ∀ body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout,
      let circuit : Circuit (Call.Control.model services) ctx ctx false := .unitary body
      ∀ path, charge (circuit.resourcePool path) ≤ 0)
    (perCall perQuery : Nat)
    (boundedCall : ∀ kind,
      let code := data.physical.code (services := services) kind
      ∀ path, charge (code.resourcePool path) ≤ perCall)
    (boundedQuery : ∀ index, Within (actual charge) (queries index) perQuery)
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let children := data.scopedChainChildrenWith queries (data.physical.native reflect)
    ∀ path, charge (children.circuit.resourcePool path) ≤ 6 * perQuery + 2 * perCall := by
  intro children
  have placed (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :=
    placed_bound charge (limit := 0) (data.physical.native (services := services) program)
      (native_charge data charge pure program)
  have call (kind : Call.Kind) :=
    placed_bound charge (data.physical.code (services := services) kind) (boundedCall kind)
  exact measured_bound (actual charge)
    (fun a b p => charge_seq charge plus a b p)
    children perCall perQuery
    (placed_bound charge data.sharedChainSeedCode (seed_bound data charge plus pure))
    (placed data.unseedPointProgram)
    boundedQuery
    (placed (Enable.program capacity data.physical.stream data.physical.width
      data.physical.widthBound))
    (placed (Enable.inverseProgram capacity data.physical.stream data.physical.width
      data.physical.widthBound))
    (call .division) (call .multiplication)
    (placed (SubtractSquare.program data.physical))
    (placed (Chain.Normal.program capacity))
    (placed (Chain.Normal.inverseProgram capacity))
    (placed reflect)

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
