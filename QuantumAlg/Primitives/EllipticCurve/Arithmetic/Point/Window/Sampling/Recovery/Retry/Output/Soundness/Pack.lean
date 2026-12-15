/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Cleanup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier

/-! # The actual final reset and output pack return only the certified scalar -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private def CertifiedRetryOutput {w scalarWidth : Nat} (witness : Input.Witness w scalarWidth) :
    (retryOutputShape scalarWidth).Value → Prop
  | .optionNone => True
  | .optionSome word => CertifiedScalar witness word.toNat

private lemma certified_packed_candidate {w scalarWidth : Nat}
    (witness : Input.Witness w scalarWidth) (value : (CheckedCandidateShape scalarWidth).Value)
    (holds : CertifiedCandidate witness value) :
    CertifiedRetryOutput witness (CShape.packOption value) := by
  cases value with
  | product flag word =>
    cases flag with
    | bit flag =>
      cases flag with
      | false => trivial
      | true => exact holds rfl

private lemma verified_map_values {From To : Type} [Fintype From] [Fintype To] {Q : Register}
    (state : ExecutionState From Q) (returned : ExecutionState To Q)
    (update : From → To) {decision : DecidableEq To}
    (executed : returned = @ExecutionState.mapClassical _ _ _ _ _ decision state update)
    (claim : To → Prop)
    (sound : ∀ source, 0 < (state.block source).mass → claim (update source)) :
    ∀ target, 0 < (returned.block target).mass → claim target := by
  intro target positive
  rw [executed] at positive
  obtain ⟨source, same, live⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _ state update target).mp
      positive
  exact same ▸ sound source live

variable {ctx : RuntimeCtx .quantum} {w scalarWidth layout : Nat}
  {services : ClassicalOracleModel} (witness : Input.Witness w scalarWidth)
  (ports : VerificationPorts ctx w scalarWidth)
  (environment : (StoredWordInput.model services).Environment)
  {R : Register} {H : Type} [finite : Fintype H]
  (state : State ctx R (services.HiddenState × H))

private lemma pack_original_checked_word (before : Store ctx)
    (verified : CertifiedCandidate witness (before.read (verifiedCandidateRead ports))) :
    CertifiedRetryOutput witness
      ((checkedOutputStep (services := services) ports before).1.read
        (checkedOutputRead (scalarWidth := scalarWidth))) := by
  rw [checkedOutputStep_read ports]
  exact certified_packed_candidate witness _ verified

attribute [local irreducible] Circuit.execute

private def PackCertifies : Prop :=
  ReadSupport ((packCheckedOutput services ports).execute environment R state)
    (checkedOutputRead (ctx := ctx) (scalarWidth := scalarWidth)) (CertifiedRetryOutput witness)

private lemma packed_output_certified
    (certified : ReadSupport state (verifiedCandidateRead ports) (CertifiedCandidate witness)) :
    PackCertifies witness ports environment state := by
  let After := services.HiddenState × (H × (Unit ×
    (checkedOutputBody (services := services) ports).Path))
  let update (prior : Store ctx × (services.HiddenState × H)) :
      Store (retryOutputContext ctx scalarWidth) × After :=
    let next := checkedOutputStep (services := services) ports prior.1
    (next.1, (prior.2.1, (prior.2.2, ((), next.2))))
  let read := checkedOutputRead (ctx := ctx) (scalarWidth := scalarWidth)
  let claim (label : Store (retryOutputContext ctx scalarWidth) × After) :=
    CertifiedRetryOutput witness (label.1.read read)
  let returned : State (retryOutputContext ctx scalarWidth) R After :=
    (packCheckedOutput services ports).execute environment R state
  let actual := @packCheckedOutput_execute ctx w scalarWidth services ports environment R H
    finite state
  change ∀ label, 0 < (returned.block label).mass → claim label
  refine verified_map_values state returned update (decision := fun a b => instDecidableEqProd a b)
    ?_ claim ?_
  · exact actual
  · intro source live
    exact pack_original_checked_word (services := services) witness ports source.1
      (certified source live)

private lemma cleanup_candidate_separation (scratch : CWriteRef ctx (.finite 2)) :
    scratch.key ∉ (verifiedCandidateRead ports).storageKeys := by
  change ¬List.Mem scratch.key [ports.accepted.key, ports.candidate.key]
  intro present
  rcases List.mem_cons.mp present with accepted | tail
  · exact cleanup_acceptance_separation scratch ports (List.mem_singleton.mpr accepted)
  · have different := CStorageRef.storageRef_shape_eq_of_key scratch.toCStorageRef
      ports.candidate.toCStorageRef (List.mem_singleton.mp tail)
    cases different

private lemma cleanup_and_pack_output_certified
    (physical : QubitLayout layout) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx (.finite 2))
    (certified : ReadSupport state (verifiedCandidateRead ports) (CertifiedCandidate witness)) :
    let reset := fullBankReset physical same scratch services
    let pack := packCheckedOutput services ports
    ReadSupport ((reset.seq pack).execute environment R state)
      (checkedOutputRead (scalarWidth := scalarWidth)) (CertifiedRetryOutput witness) := by
  intro reset pack
  let read := verifiedCandidateRead ports
  let afterReset := reset.execute environment R state
  let outputRead := checkedOutputRead (ctx := ctx) (scalarWidth := scalarWidth)
  have stable := reset_preserves_borrowed environment read (CertifiedCandidate witness)
    physical same scratch (cleanup_candidate_separation ports scratch) R H state certified
  have checked := packed_output_certified witness ports environment afterReset stable
  exact Circuit.supported_store_seq environment reset pack R state (fun store =>
    CertifiedRetryOutput witness (store.read outputRead))
    checked

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
