/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Branch
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Pack
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Later
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # Shared read and candidate certificates for the same paid retry circuits -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalRoutines.EllipticCurve PreparedReset
open Sampling Sampling.Recovery

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private def InputSupportAfter {base post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (environment : (Call.Control.model services).Environment)
    (state : State base Reference (services.HiddenState × History))
    {shape : CShape} (input : CInputRef post shape) (valid : shape.Value → Prop)
    (code : Circuit (Call.Control.model services) base post) : Prop :=
  ReadSupport (code.execute environment Reference state) input valid

private lemma input_support_seq_three {base saved middle post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (first : Circuit (Call.Control.model services) base saved)
    (second : Circuit (Call.Control.model services) saved middle)
    (third : Circuit (Call.Control.model services) middle post)
    (environment : (Call.Control.model services).Environment)
    (state : State base Reference (services.HiddenState × History))
    {shape : CShape} (input : CInputRef post shape) (valid : shape.Value → Prop)
    (read : ReadSupport (third.execute environment Reference (second.execute environment
      Reference (first.execute environment Reference state))) input valid) :
    InputSupportAfter environment state input valid (first.seq (second.seq third)) := by
  let before := first.execute environment Reference state
  let observe := fun store : Store post => valid (store.read input)
  exact Circuit.supported_store_seq environment first (second.seq third) Reference state
    observe (Circuit.supported_store_seq environment second third Reference before observe read)

private lemma verify_after_retained_sample {base middle final : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {reference : Register} {history : Type} [Fintype history]
    {shape : CShape} (observed : CInputRef final shape) (admitted : shape.Value → Prop)
    (environment : (StoredWordInput.model services).Environment)
    (sample : Circuit (StoredWordInput.model services) base middle)
    (retain : Circuit (StoredWordInput.model services) middle final)
    (verify : Circuit (StoredWordInput.model services) final final)
    (state : State base reference (services.HiddenState × history))
    (ready : ReadSupport (retain.execute environment reference
      (sample.execute environment reference state)) observed admitted)
    (stable : CircuitReadSupport environment observed admitted verify) :
    InputSupportAfter environment state observed admitted (sample.seq (retain.seq verify)) := by
  let afterReserve := retain.execute environment reference (sample.execute environment reference
    state)
  have post := stable reference ((history × sample.Path) × retain.Path) afterReserve ready
  exact input_support_seq_three sample retain verify environment state observed admitted post

private lemma verified_after_two_stages {services : ClassicalOracleModel}
    {base middle final : RuntimeCtx .quantum} {givenShape reportedShape : CShape}
    (read : CInputRef final givenShape) (valid : givenShape.Value → Prop)
    (reported : CInputRef final reportedShape) (claim : reportedShape.Value → Prop)
    (environment : (StoredWordInput.model services).Environment) {R : Register}
    {H : Type} [Fintype H]
    (first : Circuit (StoredWordInput.model services) base middle)
    (second : Circuit (StoredWordInput.model services) middle final)
    (verify : Circuit (StoredWordInput.model services) final final)
    (state : State base R (services.HiddenState × H))
    (ready : ReadSupport (second.execute environment R
      (first.execute environment R state)) read valid)
    (check : ∀ (J : Type) [Fintype J] (entered : State final R (services.HiddenState × J)),
      ReadSupport entered read valid → InputSupportAfter environment entered reported claim
        verify) :
    InputSupportAfter environment state reported claim (first.seq (second.seq verify)) := by
  let entered := second.execute environment R (first.execute environment R state)
  exact input_support_seq_three first second verify environment state reported claim
    (check ((H × first.Path) × second.Path) entered ready)

private lemma selected_candidate_read {ctx : RuntimeCtx .quantum} {shape : CShape}
    {services : ClassicalOracleModel} {R : Register} {H : Type} [Fintype H]
    (state : State ctx R (services.HiddenState × H))
    (flag : CInputRef ctx .bit) (read : CInputRef ctx shape) (claim : shape.Value → Prop)
    (supported : ReadSupport state read claim) (branch : Bool) :
    ReadSupport (candidateArm flag state branch) read claim :=
  selected_read_valid (model := StoredWordInput.model services) state
    (fun store => (store.read flag).toBool) (fun store => claim (store.read read)) supported branch

private lemma verified_attempts_then_output {base ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {w scalarWidth layout : Nat}
    (witness : Input.Witness w scalarWidth) (ports : VerificationPorts ctx w scalarWidth)
    (physical : QubitLayout layout) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx (.finite 2))
    (environment : (StoredWordInput.model services).Environment)
    (attempts : Circuit (StoredWordInput.model services) base ctx)
    {R : Register} {H : Type} [Fintype H] (state : State base R (services.HiddenState × H))
    (checked : InputSupportAfter environment state (verifiedCandidateRead ports)
      (CertifiedCandidate witness) attempts) :
    let cleanup := (fullBankReset physical same scratch services).seq
      (packCheckedOutput services ports)
    InputSupportAfter environment state (checkedOutputRead (ctx := ctx) (scalarWidth :=
      scalarWidth))
      (CertifiedRetryOutput witness) (attempts.seq cleanup) := by
  intro cleanup
  let out := checkedOutputRead (ctx := ctx) (scalarWidth := scalarWidth)
  have output := cleanup_and_pack_output_certified witness ports environment
    (attempts.execute environment R state) physical same scratch checked
  exact Circuit.supported_store_seq environment attempts cleanup R state
    (fun store => CertifiedRetryOutput witness (store.read out)) output

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private abbrev retryCandidate :=
  verifiedCandidateRead (Verification base capacity scalarWidth empty)

private lemma retryVerify_certifies_candidate {R : Register} {H : Type} [Fintype H]
    (state : State (RetryBank base capacity scalarWidth empty) R (services.HiddenState × H))
    (legal : ReadSupport state (Borrowed base capacity scalarWidth empty source)
      (Input.valid witness)) :
    ReadSupport ((retryVerify base capacity scalarWidth empty services source).execute
      environment R state) (retryCandidate base capacity scalarWidth empty)
      (CertifiedCandidate witness) := by
  let borrowed := Borrowed base capacity scalarWidth empty source
  let ports := Verification base capacity scalarWidth empty
  let sample := pairedRecoveryInput (retryResult base capacity scalarWidth empty)
  have fresh := retry_verifier_destinations base capacity scalarWidth empty
    (services := services) source
  exact stored_verifier_certifies_candidate witness borrowed sample ports environment state fresh
    legal

/-- The same retained verifier preserves the borrowed input and certifies its candidate
after any pair of stages that deliver the required input support. -/
private lemma verified_window_records {pre middle : RuntimeCtx .quantum} {R : Register}
    {H : Type} [Fintype H] (state : State pre R (services.HiddenState × H))
    (first : Circuit (StoredWordInput.model services) pre middle)
    (next : Circuit (StoredWordInput.model services) middle
      (RetryBank base capacity scalarWidth empty))
    (ready : ReadSupport (next.execute environment R (first.execute environment R state))
      (Borrowed base capacity scalarWidth empty source) (Input.valid witness)) :
    let verify := retryVerify base capacity scalarWidth empty services source
    let returned := (first.seq (next.seq verify)).execute environment R state
    ReadSupport returned (Borrowed base capacity scalarWidth empty source) (Input.valid witness) ∧
      ReadSupport returned (retryCandidate base capacity scalarWidth empty)
        (CertifiedCandidate witness) := by
  let read := Borrowed base capacity scalarWidth empty source
  let candidate := retryCandidate base capacity scalarWidth empty
  let verify := retryVerify base capacity scalarWidth empty services source
  have stable := retry_verify_keeps_valid base capacity scalarWidth empty environment source witness
  refine ⟨verify_after_retained_sample read (Input.valid witness) environment first next verify
    state ready stable, ?_⟩
  apply verified_after_two_stages read (Input.valid witness) candidate (CertifiedCandidate witness)
    environment first next verify state ready
  intro history _ entered legal
  exact retryVerify_certifies_candidate base capacity scalarWidth empty environment source witness
    entered legal

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
