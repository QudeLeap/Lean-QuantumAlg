/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Branch
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Decision
import all QuantumAlg.Core.Algorithm.AlgorithmRun.PositivePath
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Supported
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability

/-! # Supported work of the measured driver at a large subgroup order -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open Execution (State Store)
open EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window (WindowReflection)
open Point.Window.Query.Sparse.Source
  (testedOrder scopedRetryRun scopedMeasuredContinuation scopedFirstVerifier
   scopedLaterRound actualRetryTail)
open Point.Window.Factory.Prepared (prepareAndLoad)
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical (decision_after_tagging)
open Circuit.PathMetric (classicalWork)

attribute [local irreducible] classicalWork Circuit.PositivePath

private lemma leading_test {model : ExecutionModel} {a b c d e f : RuntimeCtx model.kind}
    (test : Circuit model a b) (load : Circuit model b c) (windows : Circuit model c d)
    (verify : Circuit model d e) (retry : Circuit model e e) (finish : Circuit model e f)
    {env : model.Environment} {R : Register} {H : Type} [Fintype H]
    (state : State a R (model.HiddenState × H)) :
    let run := ((((test.seq load).seq windows).seq verify).seq retry).seq finish
    ∀ path, run.PositivePath env state path → test.PositivePath env state path.1.1.1.1.1 := by
  intro run path active
  let prepare := test.seq load
  let ready := prepare.seq windows
  let opening := ready.seq verify
  have rounds := active.first (opening.seq retry) finish
  have first := rounds.first opening retry
  have start := first.first ready verify
  exact (start.first prepare windows).first test load

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (input : CInputRef base (Input.shape w s))
  (later : Nat)

/-- Positivity projects to the actual stored decision before any offset is loaded. -/
lemma decision_positive
    {environment : (StoredWordInput.model services).Environment} {Reference : Register}
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    {path : (scopedRetryRun base w s empty params within odd nontrivial services reflection
      input (later + 1)).code.Path}
    (active : (scopedRetryRun base w s empty params within odd nontrivial services reflection
      input (later + 1)).code.PositivePath environment state path) :
    (testedOrder base w s services input).PositivePath environment state path.1.1.1.1.1 :=
  leading_test (testedOrder base w s services input)
    (prepareAndLoad base w s (SmallOrder.Preparation.windowBaseCount s)
      empty services)
    (scopedMeasuredContinuation base w s empty params within odd nontrivial services reflection)
    (scopedFirstVerifier base w s empty services input)
    (Circuit.forRange later (fun _ => scopedLaterRound base w s empty params within odd nontrivial
      services reflection input))
    (actualRetryTail base w s empty (services := services)) (env := environment)
    (R := Reference) (H := History) state path active

local instance {α : Type} : DecidableEq α := _root_.Classical.decEq α

attribute [local irreducible] Circuit.resourcePool
  SmallOrder.Preparation.largeEnvelope SmallOrder.Preparation.code

/-- A valid large order rules out the scan on a supported path. The suffix allowance
still pays for every retry slot. Both charges use the same physical decision path. -/
lemma work_supported
    {environment : (StoredWordInput.model services).Environment} {Reference : Register}
    {limit suffix : Nat}
    (remaining : AfterDecision base w s empty params within odd nontrivial services reflection
      input later suffix)
    (card : (SmallOrder.Preparation.largeEnvelope (StoredWordInput.model services) w s
      (SmallOrder.Preparation.windowBaseCount s)).card ≤ limit)
    (witness : Input.Witness w s)
    (state : ExecutionState (Store base × services.HiddenState)
      (Register.prod base.register Reference))
    (valid : ∀ value, 0 < (state.block value).mass → Input.valid witness (value.1.read input))
    (large : Nat.lt (SmallOrder.cutoff s) witness.instanceData.subgroupOrder) :
    ∀ path, (scopedRetryRun base w s empty params within odd nontrivial services reflection
      input (later + 1)).Supports environment Reference state path →
    classicalWork.charge (scopedRetryRun base w s empty params within odd nontrivial services
      reflection input (later + 1)).code path ≤ limit + suffix := by
  intro path supported
  have active := decision_positive base w s empty params within odd nontrivial services
    reflection input later (environment := environment) (Reference := Reference)
    (History := Store base) (path := path) _ supported.positivePath
  have paid := decision_after_tagging (model := StoredWordInput.model services)
    (env := environment) (R := Reference) (ctx := base) (width := w) (scalar := s)
    (path := path.1.1.1.1.1) (count := SmallOrder.Preparation.windowBaseCount s)
    input witness state valid large card active
  exact (remaining path).trans (Nat.add_le_add_right paid suffix)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
