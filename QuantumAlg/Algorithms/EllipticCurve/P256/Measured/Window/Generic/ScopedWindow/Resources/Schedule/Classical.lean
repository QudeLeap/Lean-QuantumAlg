/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Windows
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.MeasurementCount
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Later.Round
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Budget.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Storage
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Space
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Fold

/-! # Classical cost and storage of the two P-256 schedules -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

private lemma tail_word_work : bankWork 256 1 2 = 87369 :=
  congrArg (· + feedbackWork 256 1 2) WindowTables.TableFrame.constructionBudget_tail4

private lemma full_word_work : bankWork 256 7 8 = 116440317 :=
  congrArg (· + feedbackWork 256 7 8) WindowTables.TableFrame.constructionBudget_full16

private lemma p256_query_total (cost : Nat → Nat → Nat) :
    Arithmetic.Point.Window.Sampling.queryTotal 260 256 cost =
      32 • cost 7 8 + 2 • cost 1 2 := rfl

/-- Both four-bit tails and all thirty-two full windows contribute at their actual widths. -/
lemma scoped_window_work_sum : scheduleWork 256 256 = 3726264882 :=
  (p256_query_total (bankWork 256)).trans (by
    rw [full_word_work, tail_word_work]
    decide)

private def queryAmount (w : Nat) :=
  if w < 3 then w else (WindowLookup.RuntimeParity.Word.passes (w - 3) + 3) * w

private def frameBits (w coefficient query : Nat) :=
  5 * 65536 * w + max coefficient (2 * w + w + 1 + query)

private lemma window_bits_eq (w : Nat) :
    windowBits w = frameBits w (17 * w + 36) (queryAmount w) :=
  congrArg₂ (frameBits w) (WindowTables.Outer.coefficientScratchSpace_classicalBits_eq .quantum w)
    (WindowLookup.RuntimeTable.FixedInsertion.Word.selectedScratch_classical w)

private lemma p256_bits : windowBits 256 = 83890468 :=
  (window_bits_eq 256).trans (by decide)

private lemma p256_work_bound {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {code : Circuit (StoredWordInput.model services) ctx ctx}
    (bounded : WindowBound 256 (scheduleWork 256 256) code) :
    WindowBound 256 3726264882 code :=
  ⟨bounded.1, fun path => (bounded.2 path).trans_eq scoped_window_work_sum⟩

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel)

lemma first_window_bounds :
    WindowBound 256 3726264882 (p256ScopedWindows base empty services) :=
  p256_work_bound (first_windows base 256 256 empty SparseInstance.parameters p256_width p256_odd
    p256_nontrivial services p256ScopedReflection scopedMeasurementModulus (by decide))

lemma later_window_bounds :
    WindowBound 256 3726264882 (p256ScopedLaterWindows base empty services) :=
  p256_work_bound (later_windows base 256 256 empty SparseInstance.parameters p256_width p256_odd
    p256_nontrivial services p256ScopedReflection scopedMeasurementModulus (by decide))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
