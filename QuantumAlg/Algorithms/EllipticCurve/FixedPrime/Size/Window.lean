/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Bank
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Chain
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped

/-! # One static bound for the first and later measurements, at each actual window width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution EncodedBit
open Query.Sparse.Source Query.Sparse.Sequence Sampling.Recovery
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (params : Arithmetic.Sparse.Parameters) {w : Nat}
  (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

/-- The active fan-in determines all table lengths and the stored feedback. -/
def measuredWindowSize (total high low : Nat) : Nat :=
  let child := chainSize params within odd nontrivial high low
  let bank := Sampling.scopedBankComponentBound w high low child
  let inverse := 4 + 16 * (17 + 6 * (total * 2) + 4 * 16)
  1 + (2 + 8 * (high + low + 1)) + (1 + bank + inverse)

def indexedSize {total : Nat} (index : Sampling.WindowIndex total) : Nat :=
  measuredWindowSize params within odd nontrivial total (index.queryHighRemaining w)
    (index.queryLowWidth w)

section

open Sampling (ScopedFeedbackStaticBound scopedBankFeedbackChild scoped_bank_static_size_le)

variable {params : Arithmetic.Sparse.Parameters} {outer : RuntimeCtx .quantum}
  {rows high low : Nat} (data : BankScopeProgramData params w rows high low outer)
  (services : ClassicalOracleModel)

private lemma feedback_size :
    ScopedFeedbackStaticBound data services (Reflection.Sparse.fastProgram params data.within)
      (chainSize params data.within data.odd data.nontrivial high low) := by
  intro tableCtx feedbackCtx table feedback
  unfold scopedBankFeedbackChild BankScopeProgramData.scopedFeedback
  exact chain_size_le _ services _ _

private lemma measured_window_size {total : Nat}
    (ports : Ports outer total (high + low + 1)) (scratch : CWriteRef outer (.finite 2)) :
    let reset := actualWindowResetCode ports scratch services
    let inverse := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports
    let bank := data.bankWithScopedQueries services
      (Reflection.Sparse.fastProgram params data.within)
    (reset.seq (bank.seq inverse)).size ≤
      measuredWindowSize params data.within data.odd data.nontrivial total high low := by
  intro reset inverse bank
  have resetCost := Sampling.window_reset_static_le ports scratch services
  have inverseCost := Sampling.window_inverse_static_le ports services
    (Nat.succ_le_succ data.bounded)
  have bankCost := scoped_bank_static_size_le data services
    (Reflection.Sparse.fastProgram params data.within) _ (feedback_size data services)
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size]
  exact Nat.add_le_add (Nat.add_le_add_left resetCost 1)
    (Nat.add_le_add (Nat.add_le_add_left bankCost 1) inverseCost)

end

variable (base : RuntimeCtx .quantum) (s : Nat) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel)

lemma opening_window_size (index : Sampling.WindowIndex (s + 4)) :
    (scopedFirstStep base w s empty params within odd nontrivial services
      (Reflection.Sparse.fastProgram params within) index).size ≤
        indexedSize params within odd nontrivial index := by
  let first := chronologicalBankProgramData base w s empty params within odd nontrivial index
  let ports := retainedWindowPorts first (s + 4) index.start (chronological_window_within index w)
  exact measured_window_size (retainWindowBankData first (s + 4)) services ports
    (MeasurementCells.reference _ 2 (2 * (s + 4) + 1) 0)

lemma later_window_size (index : Sampling.WindowIndex (s + 4)) :
    (scopedPaidStep base w s empty params within odd nontrivial services
      (Reflection.Sparse.fastProgram params within) index).size ≤
        indexedSize params within odd nontrivial index :=
  measured_window_size (retryWindowData base w s empty params within odd nontrivial index) services
    (retryWindowPorts base w s empty params within odd nontrivial index)
    (retryResetResult base w s empty)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
