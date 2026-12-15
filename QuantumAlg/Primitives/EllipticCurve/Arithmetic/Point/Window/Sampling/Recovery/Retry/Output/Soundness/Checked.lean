/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Sticky
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Distribution

/-! # Every stored result of a positive number of checked attempts is certified -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve PreparedReset
open Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable {base live : RuntimeCtx .quantum} {capacity scalarWidth : Nat}
  {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (read : CInputRef live (Input.shape capacity scalarWidth))
  (ports : VerificationPorts live capacity scalarWidth)
  (witness : Input.Witness capacity scalarWidth)

private def CheckedAttemptSupport {R : Register} {H : Type} [Fintype H]
    (state : State base R (services.HiddenState × H))
    (code : Circuit (StoredWordInput.model services) base live) : Prop :=
  let after := code.execute environment R state
  ReadSupport after read (Input.valid witness) ∧
    ReadSupport after (verifiedCandidateRead ports) (CertifiedCandidate witness)

/-- A paid retry may run only after rejection. A successful record survives all later attempts. -/
private lemma checked_positive_records {count : Nat}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (later : Nat)
    {R : Register} (input : OracleInput services base R)
    (opening : CheckedAttemptSupport environment read ports witness (State.skip input.state) first)
    (advance : ∀ (reference : Register) (history : Type) [Fintype history]
      (before : State live reference (services.HiddenState × history)),
      ReadSupport before read (Input.valid witness) →
      CheckedAttemptSupport environment read ports witness before pending) :
    let run := checkedPositive first pending physical same reset ports later
    let output := checkedOutputRead (ctx := live) (scalarWidth := scalarWidth)
    StoredOutputRecords run.code output (CertifiedRetryOutput witness) environment input := by
  let flag := CInputRef.storage ports.accepted.toCStorageRef
  let attempts := first.seq (Circuit.forRange later (fun _ => .ifBit flag (.id _) pending))
  have retained := checked_retry_loop_support environment first pending flag read
    (verifiedCandidateRead ports) (Input.valid witness) (CertifiedCandidate witness)
    later (State.skip input.state) opening advance
  exact verified_attempts_then_output witness ports physical same reset environment
    attempts (State.skip input.state) retained

/-- The stored optional result is certified for every supported final record. -/
private lemma checked_positive_support {base live : RuntimeCtx .quantum}
    {w s : Nat} {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    (read : CInputRef live (Input.shape w s)) (ports : VerificationPorts live w s)
    (witness : Input.Witness w s) {count : Nat}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (later : Nat)
    {R : Register} (input : OracleInput services base R)
    (opening : CheckedAttemptSupport environment read ports witness (State.skip input.state) first)
    (advance : ∀ (reference : Register) (history : Type) [Fintype history]
      (before : State live reference (Prod services.HiddenState history)),
      ReadSupport before read (Input.valid witness) →
      CheckedAttemptSupport environment read ports witness before pending) :
    let run := checkedPositive first pending physical same reset ports later
    ∀ value ∈ (run.outputDistribution environment input).support,
      CertifiedRetryOutput witness value := by
  let run := checkedPositive first pending physical same reset ports later
  let output := checkedOutputRead (ctx := live) (scalarWidth := s)
  have records := checked_positive_records environment read ports witness first pending
    physical same reset later input opening advance
  exact stored_output_supported_of_records run.code output (CertifiedRetryOutput witness)
    environment input records

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
