/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Parameters
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Frames
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Measured
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Hybrid
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Windows
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Context
import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Trace.Resident.Control
import all QuantumAlg.Core.Execution.Trace.ClassicalRoles
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Core.Execution.Borrowed.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program

/-! # Independent classical resource formulas for the fixed-prime run -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Query.Sparse.Sequence.BankScopeProgramData Sampling.Recovery
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
open Circuit.PathMetric

attribute [local irreducible] Circuit.peakResidentSpace Circuit.peakAuxiliarySpace
  RuntimeCtx.residentSpace

/-- Empty retries allocate just the output. Positive retries share the same verifier and bank. -/
def auxiliaryBits (w s : Nat) : Nat → Nat
  | 0 => resultBits s
  | _ + 1 =>
    max (preparationBits w s) (max (scanBits w s) (measuredBits w s (windowBits w)))

/-- The caller's original record stays live throughout all phases. -/
def residentBits (w s rounds : Nat) := auxiliaryBits w s rounds + (7 * w + s + 4)

private def measuredOperations (w s later : Nat) :=
  measuredWork w s (scheduleWork w s) (checkingPool .empty w s).card later

/-- All branch combinations in the syntax, including mismatched decisions. -/
def operations (w s : Nat) : Nat → Nat
  | 0 => 0
  | later + 1 => fullDecision w s + max 2 (measuredOperations w s later)

/-- The order in the input fixes the paid decision and the selected continuation. -/
def supportedOperations (w s order : Nat) : Nat → Nat
  | 0 => 0
  | later + 1 => supportedWork w s order (measuredOperations w s later)

variable (F : Field) (s rounds : Nat)

private def spec : ModulusSpec F.w := ⟨F.p, F.prime.two_le, F.fits.le⟩

private abbrev reflect := Reflection.Sparse.fastProgram F.params F.within

private lemma opening_banks :
    WindowBound F.w (scheduleWork F.w s)
      (scopedMeasuredWindows (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
        .empty (reflect F)) :=
  first_windows (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial .empty
    (reflect F) (spec F) (Nat.lt_of_lt_of_le (by decide : 0 < 2) F.wide)

private lemma later_banks :
    WindowBound F.w (scheduleWork F.w s)
      (scopedLaterWindows (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
        .empty (reflect F)) :=
  later_windows (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial .empty
    (reflect F) (spec F) (Nat.lt_of_lt_of_le (by decide : 0 < 2) F.wide)

private abbrev continuation (later : Nat) :=
  measuredTail (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
    .empty (reflect F) (source F s) later

private lemma measured_operations (later : Nat) :
    WorkWithin (continuation F s later) (measuredOperations F.w s later) :=
  measured_work (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial .empty
    (reflect F) (source F s) le_rfl (opening_banks F s).2 (later_banks F s).2 later

private lemma measured_resident (later : Nat) :
    (continuation F s later).ClassicalBound
      (measuredBits F.w s (windowBits F.w) + (pre F s).residentSpace .classicalBits) :=
  measured_peak (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial .empty
    (reflect F) (source F s) (opening_banks F s).1 (later_banks F s).1 later

private lemma resident_bound :
    (run F s rounds).code.ClassicalBound
      (auxiliaryBits F.w s rounds + (pre F s).residentSpace .classicalBits) := by
  cases rounds with
  | zero =>
    rw [auxiliaryBits, ← output_bits s (pre F s)]
    exact Circuit.ClassicalBound.retain _ _ _ _
  | succ later =>
    exact positive_peak (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
      (reflect F) (source F s) (measured_resident F s later)

lemma classical_peaks (path : (run F s rounds).code.Path) :
    (run F s rounds).code.peakResidentSpace path .classicalBits ≤ residentBits F.w s rounds ∧
    (run F s rounds).code.peakAuxiliarySpace path .classicalBits ≤ auxiliaryBits F.w s rounds := by
  have res := resident_bound F s rounds path
  have aux := Circuit.peakAuxiliaryClassical_le_of_resident (run F s rounds).code path
    (auxiliaryBits F.w s rounds) res
  have zero : (pre F s).auxiliarySpace = 0 := Input.Context.auxiliarySpace .quantum F.w s
  rw [borrowed_bits] at res
  rw [zero, Pi.zero_apply, Nat.add_zero] at aux
  exact ⟨res, aux⟩

lemma classical_work :
    WorkWithin (run F s rounds).code (operations F.w s rounds) := by
  cases rounds with
  | zero => exact fun _ => le_rfl
  | succ later =>
    exact positive_work (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
      (reflect F) (source F s) (measured_operations F s later)

lemma supported_work (env : model.Environment) {R : Register}
    (input : OracleInput .empty (pre F s) R) (witness : Input.Witness F.w s)
    (valid : domain F s witness input.caller.localState)
    (path : (run F s rounds).code.Path)
    (supported : (run F s rounds).Supports env R input.state path) :
    classicalWork.charge (run F s rounds).code path ≤
      supportedOperations F.w s witness.instanceData.subgroupOrder rounds := by
  cases rounds with
  | zero => exact le_rfl
  | succ later =>
    exact positive_supported (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
      (reflect F) (source F s) (measured_operations F s later) env R witness input.state
      (fun entry live => valid.2 entry.1 (input.caller_local_mass_pos_of_joint entry live))
      supported

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
