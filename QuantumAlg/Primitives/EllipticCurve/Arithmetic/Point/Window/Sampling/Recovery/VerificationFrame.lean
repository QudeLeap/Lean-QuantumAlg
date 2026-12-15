/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerifiedWeight
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Continuation
import all QuantumAlg.Core.Execution.Classical.Retained.Execution
import all QuantumAlg.Core.Execution.Classical.Retained.Read

/-! # The paid verifier uses fresh retained outputs and the unchanged measured references -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open QuantumFourierTransform.Semiclassical.Window

attribute [local instance] Classical.decEq

private def verificationShapes (w scalarWidth : Nat) : List CShape :=
  [.bit, .unsignedWord (scalarWidth + 4), .bit, PointShape w, .bit]

private abbrev verificationContext (ctx : RuntimeCtx .quantum) (w scalarWidth : Nat) :=
  RetainedCells.context ctx (verificationShapes w scalarWidth)

private structure VerificationPorts (ctx : RuntimeCtx .quantum) (w scalarWidth : Nat) where
  inverseSuccess : CWriteRef ctx .bit
  candidate : CWriteRef ctx (.unsignedWord (scalarWidth + 4))
  reconstruction : CWriteRef ctx .bit
  scalarResult : CWriteRef ctx (PointShape w)
  accepted : CWriteRef ctx .bit

private def verificationPortsOfCells {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat} :
    RetainedCells.Cells ctx (verificationShapes w scalarWidth) →
      VerificationPorts ctx w scalarWidth
  | .cons inverse (.cons candidate (.cons reconstruction (.cons scalar (.cons accepted .nil)))) =>
      ⟨inverse.ref, candidate.ref, reconstruction.ref, scalar.ref, accepted.ref⟩

private def VerificationPorts.keys {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (ports : VerificationPorts ctx w scalarWidth) : List StorageKey :=
  [ports.inverseSuccess.key, ports.candidate.key, ports.reconstruction.key,
    ports.scalarResult.key, ports.accepted.key]

private lemma verificationPorts_keys {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (cells : RetainedCells.Cells ctx (verificationShapes w scalarWidth)) :
    (verificationPortsOfCells cells).keys = cells.keys :=
  match cells with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => rfl

private def verificationPorts (ctx : RuntimeCtx .quantum) (w scalarWidth : Nat) :
    VerificationPorts (verificationContext ctx w scalarWidth) w scalarWidth :=
  verificationPortsOfCells (RetainedCells.references ctx (verificationShapes w scalarWidth))

private abbrev verificationTransport (ctx : RuntimeCtx .quantum) (w scalarWidth : Nat) :=
  RetainedCells.transport ctx (verificationShapes w scalarWidth)

private lemma lifted_frequency_read {ctx : RuntimeCtx .quantum} {count : Nat}
    (shapes : List CShape) (results : BitPosition count → CWriteRef ctx (.finite 2))
    (stream : Fin 2) (store : Store ctx) :
    Decode.storedFrequency (fun position =>
      (RetainedCells.transport ctx shapes).liftWrite (results position)) stream
        (RetainedCells.pushStore ctx shapes store) = Decode.storedFrequency results stream store :=
  by
    have reads :
        (fun bit : Fin count => ((RetainedCells.pushStore ctx shapes store).read
          (.storage ((RetainedCells.transport ctx shapes).liftWrite
            (results (stream, bit))).toCStorageRef)).toFin) =
        (fun bit : Fin count =>
          (store.read (.storage (results (stream, bit)).toCStorageRef)).toFin) := by
      funext bit
      let result := results (stream, bit)
      have preserved := RetainedCells.pushStore_read_liftInput ctx shapes store
        (.storage result.toCStorageRef)
      rw [ClassicalWorkspace.Transport.liftWrite_input (RetainedCells.transport ctx shapes)
        result] at preserved
      exact congrArg CShape.Value.toFin preserved
    unfold Decode.storedFrequency Decode.storedStream
    rw [reads]

private lemma lifted_recoverable_event {ctx : RuntimeCtx .quantum} {width order : Nat}
    (shapes : List CShape) (secret : ZMod order)
    (results : BitPosition width → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    recoverableOutcomeEvent secret (fun position =>
      (RetainedCells.transport ctx shapes).liftWrite (results position))
        (RetainedCells.pushStore ctx shapes store) = recoverableOutcomeEvent secret results store :=
  by
    unfold recoverableOutcomeEvent recoveryBranch
    rw [lifted_frequency_read shapes results 0 store, lifted_frequency_read shapes results 1 store]

private lemma record_weight_register_transport {C : Type} [Fintype C]
    {R S Reference : Register} (same : R = S) (state : ExecutionState C (R.prod Reference))
    (event : C → Bool) :
    (Eq.mp (congrArg (fun register => ExecutionState C (register.prod Reference)) same)
      state).effectWeight (recordEventEffect (S.prod Reference) event) =
        state.effectWeight (recordEventEffect (R.prod Reference) event) := by
  cases same
  rfl

private lemma record_mass_register_transport {C : Type} [Fintype C]
    {R S Reference : Register} (same : R = S) (state : ExecutionState C (R.prod Reference))
    (record : C) :
    ((Eq.mp (congrArg (fun register => ExecutionState C (register.prod Reference)) same)
      state).block record).mass = (state.block record).mass := by
  cases same
  rfl

private lemma reserve_event_weight {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (shapes : List CShape) (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (event : Store ctx → Bool) (extended : Store (RetainedCells.context ctx shapes) → Bool)
    (same : ∀ store, extended (RetainedCells.pushStore ctx shapes store) = event store) :
    ((RetainedCells.allocate (model := StoredWordInput.model services) ctx shapes).execute
        environment Reference state).effectWeight
      (fun entry => recordEventEffect _ extended entry.1) =
        state.effectWeight (fun entry => recordEventEffect _ event entry.1) := by
  change ((RetainedCells.allocate (model := StoredWordInput.model services) ctx shapes).execute
      environment Reference state).effectWeight (recordEventEffect _ (fun entry =>
        extended entry.1)) = state.effectWeight (recordEventEffect _ (fun entry => event entry.1))
  rw [RetainedCells.allocate_execute, record_weight_register_transport
    (same := (RetainedCells.context_register ctx shapes).symm),
    ExecutionState.effectWeight_mapClassical_decision]
  apply congrArg (fun observed => state.effectWeight observed)
  funext entry
  unfold recordEventEffect
  exact congrArg (fun selected : Bool => if selected = true then
    Effect.one (ctx.register.prod Reference) else Effect.zero _) (same entry.1)

private lemma reserve_input_support {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (shapes : List CShape) (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    {shape : CShape} (input : CInputRef ctx shape) (valid : shape.Value → Prop)
    (support : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read input)) :
    let reserve := RetainedCells.allocate (model := StoredWordInput.model services) ctx shapes
    let returned := reserve.execute environment Reference state
    ∀ entry, 0 < (returned.block entry).mass →
      valid (entry.1.read ((RetainedCells.transport ctx shapes).liftInput input)) := by
  dsimp only
  intro entry positive
  rw [RetainedCells.allocate_execute, record_mass_register_transport
    (same := (RetainedCells.context_register ctx shapes).symm)] at positive
  obtain ⟨original, same, live⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ (Classical.decEq _) _
      state _ entry).mp positive
  have unchanged := congrArg Prod.fst same
  rw [← unchanged, RetainedCells.pushStore_read_liftInput]
  exact support original live

private lemma verificationPorts_free {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    {services : ClassicalOracleModel} (input : CInputRef ctx (Input.shape w scalarWidth)) :
    let ports := verificationPorts ctx w scalarWidth
    let borrowed := (verificationTransport ctx w scalarWidth).liftInput input
    Nearest.storedCheckFree (model := StoredWordInput.model services) borrowed
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted :=
  by
    let shapes := verificationShapes w scalarWidth
    let cells := RetainedCells.references ctx shapes
    let ports := verificationPortsOfCells cells
    let transport := verificationTransport ctx w scalarWidth
    change ports.keys.Nodup ∧ ∀ key ∈ ports.keys, key ∉ (transport.liftInput input).storageKeys
    rw [verificationPorts_keys cells, transport.liftInput_storageKeys input]
    refine ⟨RetainedCells.references_keys_nodup ctx shapes, ?_⟩
    intro key allocated original
    exact List.disjoint_left.mp (RetainedCells.references_keys_disjoint_base ctx shapes)
      allocated (CInputRef.storageKeys_subset_context input original)

private def verifyRetainedOutcomes {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (services : ClassicalOracleModel) (input : CInputRef ctx (Input.shape w scalarWidth))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2)) :
    Circuit (StoredWordInput.model services) ctx (verificationContext ctx w scalarWidth) :=
  let transport := verificationTransport ctx w scalarWidth
  let ports := verificationPorts ctx w scalarWidth
  let verify := Nearest.recoverAndVerifyStored (model := StoredWordInput.model services)
    (transport.liftInput input) (pairedRecoveryInput (fun position =>
      transport.liftWrite (results position))) ports.inverseSuccess ports.candidate
    ports.reconstruction ports.scalarResult ports.accepted
  (RetainedCells.allocate (model := StoredWordInput.model services) ctx
    (verificationShapes w scalarWidth)).seq verify

private lemma verifyRetainedOutcomes_weight_le
    {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat} {services : ClassicalOracleModel}
    (witness : Input.Witness w scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))
    (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (valid : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input)) :
    let verify := verifyRetainedOutcomes services input results
    let ports := verificationPorts ctx w scalarWidth
    state.effectWeight (fun entry =>
      recordEventEffect _ (recoverableOutcomeEvent secret.secret results) entry.1) ≤
      (verify.execute environment Reference state).effectWeight (fun entry =>
        recordEventEffect _ (acceptedRead ports.accepted) entry.1) := by
  dsimp only [verifyRetainedOutcomes]
  let shapes := verificationShapes w scalarWidth
  let transport := verificationTransport ctx w scalarWidth
  let ports := verificationPorts ctx w scalarWidth
  let before := recoverableOutcomeEvent secret.secret results
  let kept := fun position => transport.liftWrite (results position)
  let after := recoverableOutcomeEvent secret.secret kept
  let reserve := RetainedCells.allocate (model := StoredWordInput.model services) ctx shapes
  let reserved := reserve.execute environment Reference state
  have retained := reserve_event_weight shapes environment state before after
    (lifted_recoverable_event shapes secret.secret results)
  have support := reserve_input_support shapes environment state input (Input.valid witness) valid
  have verified := recoverableOutcome_verified_weight witness secret (transport.liftInput input)
    kept ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted
    (verificationPorts_free (services := services) input) environment reserved support
  rw [Factory.Prepared.continuation_store_effectWeight]
  exact retained.ge.trans verified

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
