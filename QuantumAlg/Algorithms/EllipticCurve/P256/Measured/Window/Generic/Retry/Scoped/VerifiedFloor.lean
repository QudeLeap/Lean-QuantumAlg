/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Distribution
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Probability.Domain
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Probability.Offset
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run

import Mathlib.Tactic.NormNum

/-! # The general sparse success law at the P-256 order and width -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution (OracleInput)
open PrimeFieldShortWeierstrass
open Arithmetic.Point.Window
open Arithmetic.Point.Window.Query.Sparse.Source
  (ScopedOutputLaw verified_sparse_success sparse_scoped_distribution)
open Arithmetic.Point.Window.Query.Sparse.Source.PreparedReset (PositiveReadDomain)
open Arithmetic.P256.Point.Window.Sampling (p256ScopedRetryRun p256_width p256_odd p256_nontrivial)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype Sampling.windowCount

private abbrev openingBase := ClassicalRoutines.EllipticCurve.Input.Context.pre .quantum 256 256

private abbrev openingEmpty :=
  ClassicalRoutines.EllipticCurve.Input.Context.quantumWires .quantum 256 256

private abbrev openingInput :=
  ClassicalRoutines.EllipticCurve.Input.Context.reference .quantum 256 256

private abbrev parameters := Arithmetic.P256.SparseInstance.parameters

private lemma paid_four_fifths (I : DomainParameters.PublicKeyInstance) :
    (4 / 5 : ℝ) ≤ Factory.Prepared.calibratedPaidMean (p256InputWitness I) :=
  Factory.Prepared.calibratedPayoff_paid_four_fifths _ (p256_offset_bounds (p256_input_order I))

private def SelectedOutputFloor {witness : ClassicalRoutines.EllipticCurve.Input.Witness 256 256}
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (observed : PMF (CShape.option (.unsignedWord 260)).Value) (floor : ℝ) : Prop :=
  ENNReal.ofReal floor ≤ observed (.optionSome (CShape.wordOfNat 260 secret.secret.val))

private lemma four_fifths_le_one : (4 / 5 : ℝ) ≤ 1 := by
  norm_num

private def verificationFailure (later : Nat) : ℝ :=
  (1 - 4 / 5) ^ (later + 1)

private lemma singleVerification : 1 - verificationFailure 0 = 4 / 5 := by
  norm_num [verificationFailure]

private lemma tripleVerification : 1 - verificationFailure 2 = 124 / 125 := by
  norm_num [verificationFailure]

variable {services : ClassicalOracleModel} {R : Register}
  (environment : (EncodedBit.StoredWordInput.model services).Environment)
  (I : DomainParameters.PublicKeyInstance)
  (secret : SecretInput (ECDLP.Canonical.problem (p256InputWitness I).instanceData))

private lemma selected_output_law (input : OracleInput services openingBase R) (count : Nat) :
    (p256ScopedRetryRun openingBase openingEmpty services openingInput count).outputDistribution
      environment input =
    @sparse_scoped_distribution 256 256 parameters p256_width p256_odd p256_nontrivial
      services environment R input count := rfl

private lemma p256_scoped_output_floor_of_law (law : ScopedOutputLaw)
    (input : OracleInput services openingBase R)
    (legal : PositiveReadDomain (Execution.State.skip input.state) openingInput
      (ClassicalRoutines.EllipticCurve.Input.valid (p256InputWitness I))) (later : Nat) {floor : ℝ}
    (bound : 1 - verificationFailure later = floor) :
    SelectedOutputFloor (witness := p256InputWitness I) secret
      ((p256ScopedRetryRun openingBase openingEmpty services openingInput
        (later + 1)).outputDistribution environment input) floor := by
  rw [selected_output_law]
  subst floor
  have checked := @law 256 256 parameters p256_width p256_odd p256_nontrivial
    services environment R input (p256InputWitness I) legal (p256_input_large I)
    (p256_input_modulus I) (later + 1) (4 / 5) four_fifths_le_one (paid_four_fifths I)
  exact @verified_sparse_success 256 256 (p256InputWitness I) secret _ (later + 1) (4 / 5)
    four_fifths_le_one checked

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
