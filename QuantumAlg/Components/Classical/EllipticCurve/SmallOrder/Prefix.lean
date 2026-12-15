/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.Context
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input
import all QuantumAlg.Core.Algorithm.AlgorithmRun

/-!
# Paid small-order search before a possible quantum continuation

The original raw record supplies the order and every scan operand. Two actual
retained cells hold the decision and the optional result at width `s+4`.
A fixed Boolean branch executes the existing scan exactly when the paid cutoff
accepts. The other arm preserves the initially absent result. Its retained
false flag permits a later quantum continuation; this prefix alone makes no
claim to solve large-order inputs.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix

open Execution

noncomputable section

/-- The optional scalar has the same width as the four-extra-bit Fourier output. -/
def outputShape (capacity : Nat) : CShape := .option (.unsignedWord (capacity + 4))

/-- First retain the actual optional result, initially absent. -/
def resultCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) : RuntimeCtx kind :=
  ctx.addRetained ctx.canonicalFreshKey (outputShape capacity) ctx.canonicalFreshKey_fresh

/-- The decision remains available beside the actual result and the entire caller context. -/
def post {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) : RuntimeCtx kind :=
  let inner := resultCtx ctx capacity
  inner.addRetained inner.canonicalFreshKey .bit inner.canonicalFreshKey_fresh

/-- The flag names the second actual retained cell. -/
def flagRef {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :
    CWriteRef (post ctx capacity) .bit :=
  let inner := resultCtx ctx capacity
  CWriteRef.retainedHead inner inner.canonicalFreshKey .bit inner.canonicalFreshKey_fresh

/-- The result names the first retained cell beneath the flag. -/
def resultRef {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :
    CWriteRef (post ctx capacity) (outputShape capacity) :=
  let inner := resultCtx ctx capacity
  (CWriteRef.retainedHead ctx ctx.canonicalFreshKey (outputShape capacity)
    ctx.canonicalFreshKey_fresh).underRetained inner.canonicalFreshKey .bit
      inner.canonicalFreshKey_fresh

/-- Every original structural read survives both actual retained allocations. -/
def liftInput {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (capacity : Nat) (input : CInputRef ctx shape) : CInputRef (post ctx capacity) shape :=
  let inner := resultCtx ctx capacity
  (input.underRetained ctx.canonicalFreshKey (outputShape capacity)
    ctx.canonicalFreshKey_fresh).underRetained inner.canonicalFreshKey .bit
      inner.canonicalFreshKey_fresh

/-- Retaining only classical cells preserves all existing physical quantum wires. -/
lemma post_quantumWires {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :
    (post ctx capacity).quantumWires = ctx.quantumWires := rfl

/-- The full quantum carrier is identical, including every original owned or borrowed bank. -/
lemma post_register {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :
    (post ctx capacity).register = ctx.register := rfl

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The only stored arms are the actual bounded scan and the identity continuation. -/
def selected (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity)) :
    Circuit model ctx ctx :=
  .ifBit (Cutoff.flagRead flag) (Scan.Input.into input output) (.id ctx)

/-- The real order comparison precedes the fixed small-order arm. -/
def body (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity)) :
    Circuit model ctx ctx :=
  .seq (Cutoff.into (EllipticCurve.Input.orderRef input) flag) (selected input flag output)

/-- The optional result and decision flag are allocated by two real retain instructions. -/
def allocate (ctx : RuntimeCtx model.kind) (capacity : Nat) :
    Circuit model ctx (post ctx capacity) :=
  let inner := resultCtx ctx capacity
  .seq (.retain ctx ctx.canonicalFreshKey (outputShape capacity) ctx.canonicalFreshKey_fresh)
    (.retain inner inner.canonicalFreshKey .bit inner.canonicalFreshKey_fresh)

/-- Actual retention precedes the paid cutoff and its selected fixed child. -/
def code (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Circuit model ctx (post ctx capacity) :=
  .seq (allocate ctx capacity)
    (body (liftInput capacity input) (flagRef ctx capacity) (resultRef ctx capacity))

/-- A complete output lists the flag, result, and every retained caller entry. -/
def run (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    AlgorithmRun model ctx (post ctx capacity) (outputShape capacity) where
  code := code input
  output := Output.all (post ctx capacity) (.read (.storage (resultRef ctx capacity).toCStorageRef))

/-- The closed raw-input run is determined entirely by its public capacities. -/
def canonicalRun (width capacity : Nat) :
    AlgorithmRun model (EllipticCurve.Input.Context.pre model.kind width capacity)
      (post (EllipticCurve.Input.Context.pre model.kind width capacity) capacity)
      (outputShape capacity) :=
  run (EllipticCurve.Input.Context.reference model.kind width capacity)

omit [BitWord.Selected model] in
/-- Only the canonical raw-input caller has no incoming quantum systems. -/
lemma canonicalPost_noQuantum (width capacity : Nat) :
    (post (EllipticCurve.Input.Context.pre model.kind width capacity) capacity).quantumWires = [] :=
  (post_quantumWires _ _).trans (EllipticCurve.Input.Context.quantumWires _ _ _)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix
