/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Branch
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Frames
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Measured
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Windows
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Decision
import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program

/-! # Classical work and resident space of the unbranched measured driver -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window (WindowReflection)
open Point.Window.Query.Sparse.Source
  (testedOrder scopedRetryRun scopedMeasuredWindows scopedLaterWindows)
open Point.Window.Query.Sparse.Sequence.BankScopeProgramData (windowBits)
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
  (WindowBound measuredWork measured_work measured_peak measuredBits preparationBits
   checkingPool WorkWithin decision_work)
open Circuit.PathMetric (classicalWork)

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (input : CInputRef base (Input.shape w s))
  (later : Nat)

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace classicalWork

section Windows

variable {windows : Nat}
  (first : WindowBound w windows
    (scopedMeasuredWindows base w s empty params within odd nontrivial services reflection))
  (retry : WindowBound w windows
    (scopedLaterWindows base w s empty params within odd nontrivial services reflection))

include first retry in
lemma after_decision {check : Nat} (card : (checkingPool services w s).card ≤ check) :
    AfterDecision base w s empty params within odd nontrivial services reflection input later
      (measuredWork w s windows check later) := by
  intro path
  obtain ⟨rest, charge, _⟩ := split_initial base w s empty params within odd nontrivial services
    reflection input later path
  have suffix := measured_work base w s empty params within odd nontrivial services reflection
    input card first.2 retry.2 later rest
  exact charge.trans_le (Nat.add_le_add (Nat.le_refl _) suffix)

private lemma test_peak :
    (testedOrder base w s services input).ClassicalBound
      (preparationBits w s + base.residentSpace .classicalBits) :=
  fun path => SmallOrder.Preparation.code_resident_le (model := StoredWordInput.model services)
    (SmallOrder.Preparation.windowBaseCount s) input path .classicalBits

include first retry in
lemma classical_peak {limit : Nat}
    (opening : preparationBits w s ≤ limit)
    (measured : measuredBits w s (windowBits w) ≤ limit) :
    (scopedRetryRun base w s empty params within odd nontrivial services reflection
      input (later + 1)).code.ClassicalBound (limit + base.residentSpace .classicalBits) := by
  intro path
  obtain ⟨rest, _, peak⟩ := split_initial base w s empty params within odd nontrivial services
    reflection input later path
  have start := test_peak base w s services input path.1.1.1.1.1
  have finish := measured_peak base w s empty params within odd nontrivial services reflection
    input (bank := windowBits w) first.1 retry.1 later rest
  exact (congrFun peak .classicalBits).trans_le (Nat.max_le.mpr
    ⟨start.trans (Nat.add_le_add opening le_rfl), finish.trans (Nat.add_le_add measured le_rfl)⟩)

end Windows

variable {suffix limit : Nat}
  (bound : AfterDecision base w s empty params within odd nontrivial services reflection
    input later suffix)

include bound in
lemma work_all_paths
    (card : (SmallOrder.Preparation.envelope (StoredWordInput.model services) w s
      (SmallOrder.Preparation.windowBaseCount s)).card ≤ limit) :
    WorkWithin (scopedRetryRun base w s empty params within odd nontrivial services reflection
      input (later + 1)).code (limit + suffix) := by
  intro path
  have decision := decision_work (model := StoredWordInput.model services)
    (SmallOrder.Preparation.windowBaseCount s) input limit card
  exact (bound path).trans (Nat.add_le_add_right (decision path.1.1.1.1.1) suffix)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
