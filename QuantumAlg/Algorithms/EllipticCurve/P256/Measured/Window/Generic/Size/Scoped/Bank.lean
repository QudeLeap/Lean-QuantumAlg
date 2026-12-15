/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Bank
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Bank.Arithmetic
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Column.Physical
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Chain
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Query.Body
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Chain

/-! # Count the actual scoped queries with the original table allocation and readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution ClassicalWorkspace EncodedBit
open ClassicalRoutines.EllipticCurve.WindowTables
open Arithmetic.Point.Window.Query.Sparse.Source Arithmetic.Point.Window.Query.Sparse.Sequence
open Arithmetic.Point.Window Arithmetic.Point.Window.Sampling
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

section

variable {ctx : RuntimeCtx .quantum} {high low : Nat} {bounded : high + low ≤ 15}
  (data : WindowProgramData SparseInstance.parameters 256 high low ctx bounded)
  (wires : (QubitLayout.canonical (Arithmetic.Point.Window.encoding 256).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ position, (data.feedback.parity position).role = .workspace)
  (services : ClassicalOracleModel)

private lemma p256_scoped_chain_literal_queries_le :
    (data.physicalScopedChain wires roles services SparseInstance.reflectionProgram).size ≤
      107156495607 + 591146224 := by
  refine (p256_scoped_chain_static_size data wires roles services).trans ?_
  have total := Arithmetic.Point.Window.six_bounds (data.physicalScopedQuery wires roles services)
    (fun _ => 17859415929) (p256_scoped_query_literal_size_le data wires roles services)
  exact Nat.add_le_add_right (Nat.add_le_add_left total 19) 591146238

end

private lemma scoped_reset_and_readout_size
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (reset bank readout : Circuit model ctx ctx true)
    (resetBound : reset.size ≤ 130) (readoutBound : readout.size ≤ 51220) :
    (reset.seq (bank.seq readout)).size ≤ 51352 + bank.size := by
  simp only [Circuit.circuit_seq_size]
  omega

private lemma scoped_window_static_overhead
    {outer : RuntimeCtx .quantum} {active : Nat} (services : ClassicalOracleModel)
    (ports : Ports outer 260 active) (destination : CWriteRef outer (.finite 2))
    (activeBound : active ≤ 16)
    (bank : Circuit (StoredWordInput.model services) outer outer true) :
    let reset := actualWindowResetCode ports destination services
    let measured := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports
    (reset.seq (bank.seq measured)).size ≤ 51352 + bank.size := by
  have reset := window_reset_static_le ports destination services
  have inverse := window_inverse_static_le ports services activeBound
  apply scoped_reset_and_readout_size
  · exact reset.trans (by omega)
  · exact inverse

variable {outer : RuntimeCtx .quantum} {rows high low : Nat}
  (data : BankScopeProgramData SparseInstance.parameters 256 rows high low outer)
  (services : ClassicalOracleModel)

private lemma scoped_feedback_with_literal_query_size :
    ScopedFeedbackStaticBound data services SparseInstance.reflectionProgram
      (107156495607 + 591146224) := by
  intro tableCtx feedbackCtx table feedback
  unfold scopedBankFeedbackChild BankScopeProgramData.scopedFeedback
  exact p256_scoped_chain_literal_queries_le _ _ _ services

private lemma scoped_bank_with_literal_query_size :
    (data.bankWithScopedQueries services SparseInstance.reflectionProgram).size ≤
      scopedBankComponentBound 256 high low (107156495607 + 591146224) :=
  @scoped_bank_static_size_le outer SparseInstance.parameters 256 rows high low
    data services SparseInstance.reflectionProgram (107156495607 + 591146224)
    (scoped_feedback_with_literal_query_size data services)

private lemma scoped_window_with_literal_query_and_table_size
    (ports : Ports outer 260 (high + low + 1)) (destination : CWriteRef outer (.finite 2))
    :
    let reset := actualWindowResetCode ports destination services
    let measured := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports
    let bank := data.bankWithScopedQueries services SparseInstance.reflectionProgram
    (reset.seq (bank.seq measured)).size ≤ 107433788500 + 591146224 := by
  let bank := data.bankWithScopedQueries services SparseInstance.reflectionProgram
  have bounded : Nat.le (Nat.add high low) 15 := data.bounded
  have active : Nat.le (Nat.succ (Nat.add high low)) 16 := Nat.succ_le_succ bounded
  have overhead := scoped_window_static_overhead services ports destination active bank
  have bankSize := scoped_bank_with_literal_query_size data services
  have rowsFit : Nat.le (Nat.pow 2 low) 256 := data.fits
  have caps := scoped_bank_components_with_overhead high low 591146224 active rowsFit
  exact overhead.trans ((Nat.add_le_add_left bankSize 51352).trans caps)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
