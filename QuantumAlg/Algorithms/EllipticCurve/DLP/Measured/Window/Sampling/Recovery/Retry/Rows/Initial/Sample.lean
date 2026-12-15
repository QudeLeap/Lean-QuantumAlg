/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Protected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.OperandTransport

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Operand

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Operand.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Correctness

/-! # The complete original opening sampling schedule preserves each paid operand. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalWorkspace Sampling Sampling.Recovery
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open Query.Sparse.Source.PreparedReset Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

variable {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

attribute [local irreducible] Circuit.execute Circuit.pathFintype

-- The sampled first-round proof carries the initial paid operand through the measured record.
private lemma sampled_first_round_keeps_operand {Reference : Register} {History : Type}
    [Fintype History] (state : State base Reference (services.HiddenState × History))
    (legal : PositiveReadDomain state source (Input.valid witness))
    (large : FirstWindowLargeOrder witness) (row : WindowIndex (scalarWidth + 4)) :
    InputSupportAfter environment state
      (firstRetainedOperand base capacity scalarWidth empty params within odd nontrivial row)
      (RetryPaidOperandDomain capacity scalarWidth witness row)
      (sparseRoundSampling base capacity scalarWidth empty params within odd nontrivial
        services source) := by
  let prepare := Factory.Prepared.code base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty services source
  let reserve := reserveWindowResults base capacity scalarWidth empty services
  let windows := chronologicalWindowCode base capacity scalarWidth empty params within odd
    nontrivial services
  let steps := schedule (scalarWidth + 4)
  let measure := sequenceCode windows steps
  let start := paidRetainedState base capacity scalarWidth empty services source environment
    Reference state
  let read := firstRetainedOperand base capacity scalarWidth empty params within odd nontrivial row
  let ready := RetryPaidOperandDomain capacity scalarWidth witness row
  have inputAt := retained_chronological_division_reads base capacity scalarWidth empty
    params within odd nontrivial (positionForWindowIndex row) services source environment Reference
    state witness legal large
  have paid : ReadSupport start read ready := fun entry live =>
    initial_operand_domain_at_position base capacity scalarWidth empty params within odd
      nontrivial witness row entry.1 (inputAt entry live)
  let keeps := sequence_keeps_borrowed_reads environment read ready windows
    (opening_window_keeps_operand base capacity scalarWidth empty params within odd
      nontrivial environment witness row) steps
  have composed := input_support_seq_three prepare reserve measure environment state read ready
    (keeps Reference _ start paid)
  let layout := sparseRoundSampling_shape base capacity scalarWidth empty params within odd
    nontrivial services source
  exact (congrArg (InputSupportAfter environment state read ready) layout).mpr composed


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
