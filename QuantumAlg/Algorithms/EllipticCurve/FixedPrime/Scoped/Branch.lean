/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty

/-! # A positive retry run split at the actual order decision -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window (WindowReflection)
open Point.Window.Query.Sparse.Source
  (testedOrder measuredTail scopedRetryRun scopedMeasuredContinuation scopedFirstVerifier
   scopedLaterRound actualRetryTail)
open Point.Window.Factory.Prepared (prepareAndLoad)
open Circuit.PathMetric (classicalWork)

attribute [local irreducible] Circuit.peakResidentSpace classicalWork

section Split

variable {model : ExecutionModel} {a b c d : RuntimeCtx model.kind}

/-- Split off the test while preserving the charge and peak of one and the same suffix. -/
private def StartsWith (test : Circuit model a b) (run : Circuit model a c)
    (tail : Circuit model b c) (pick : run.Path → test.Path) : Prop :=
  ∀ path : run.Path, ∃ rest : tail.Path,
    classicalWork.charge run path = classicalWork.charge test (pick path) +
      classicalWork.charge tail rest ∧
    run.peakResidentSpace path = SpacePool.max
      (test.peakResidentSpace (pick path)) (tail.peakResidentSpace rest)

private lemma start (test : Circuit model a b) (rest : Circuit model b c) :
    StartsWith test (test.seq rest) rest (fun path => path.1) :=
  fun path => ⟨path.2, classicalWork.serial test rest path,
    Circuit.peakResidentSpace_seq test rest path⟩

private lemma regroup {α : Type} (op : α → α → α)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    {total prior next test rest tail : α}
    (left : total = op prior next) (cut : prior = op test rest) (right : tail = op rest next) :
    total = op test tail :=
  left.trans ((congrArg (fun x => op x next) cut).trans
    ((assoc test rest next).trans (congrArg (op test) right.symm)))

private lemma StartsWith.seq {test : Circuit model a b} {run : Circuit model a c}
    {tail : Circuit model b c} {pick : run.Path → test.Path}
    (prior : StartsWith test run tail pick) (next : Circuit model c d) :
    StartsWith test (run.seq next) (tail.seq next) (fun path => pick path.1) := by
  intro path
  obtain ⟨rest, charge, peak⟩ := prior path.1
  exact ⟨(rest, path.2),
    regroup Nat.add Nat.add_assoc (classicalWork.serial run next path) charge
      (classicalWork.serial tail next (rest, path.2)),
    regroup SpacePool.max SpacePool.max_assoc (Circuit.peakResidentSpace_seq run next path)
      peak (Circuit.peakResidentSpace_seq tail next (rest, path.2))⟩

private lemma separate_test {e f : RuntimeCtx model.kind}
    (test : Circuit model a b) (load : Circuit model b c) (windows : Circuit model c d)
    (verify : Circuit model d e) (retry : Circuit model e e) (finish : Circuit model e f) :
    StartsWith test (((((test.seq load).seq windows).seq verify).seq retry).seq finish)
      ((((load.seq windows).seq verify).seq retry).seq finish) (fun path => path.1.1.1.1.1) :=
  ((((start test load).seq windows).seq verify).seq retry).seq finish

end Split

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (input : CInputRef base (Input.shape w s))
  (later : Nat)

/-- A run with at least one attempt executes the original decision, then the
measured suffix used by the large-order branch. Work and residency refer to a single suffix path. -/
lemma split_initial :
    StartsWith (testedOrder base w s services input)
      (scopedRetryRun base w s empty params within odd nontrivial services reflection
        input (later + 1)).code
      (measuredTail base w s empty params within odd nontrivial services reflection input later)
      (fun path => path.1.1.1.1.1) :=
  separate_test (testedOrder base w s services input)
    (prepareAndLoad base w s (SmallOrder.Preparation.windowBaseCount s)
      empty services)
    (scopedMeasuredContinuation base w s empty params within odd nontrivial services reflection)
    (scopedFirstVerifier base w s empty services input)
    (Circuit.forRange later (fun _ => scopedLaterRound base w s empty params within odd nontrivial
      services reflection input))
    (actualRetryTail base w s empty (services := services))

/-- The same allowance pays the measured suffix for either outcome of the order test. -/
def AfterDecision (limit : Nat) : Prop :=
  ∀ path : (scopedRetryRun base w s empty params within odd nontrivial services reflection
    input (later + 1)).code.Path,
    classicalWork.charge (scopedRetryRun base w s empty params within odd nontrivial services
      reflection input (later + 1)).code path ≤
      classicalWork.charge (testedOrder base w s services input) path.1.1.1.1.1 + limit

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
