/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Recorded

/-! # Soundness transfers through the actual verifier's complete Store and Path map -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open Query.Sparse.Source.PreparedReset

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma execute_certified_record {ctx : RuntimeCtx .quantum}
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    {InputShape ReadShape : CShape}
    (code : Circuit (.quantum gates oracles operations services) ctx ctx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (input : CInputRef ctx InputShape) (admitted : InputShape.Value → Prop)
    (read : CInputRef ctx ReadShape) (claim : ReadShape.Value → Prop)
    (certified : CertifiedStoreRecord code environment input admitted read claim)
    {R : Register} {H : Type} [Fintype H] (state : State ctx R (services.HiddenState × H))
    (legal : ReadSupport state input admitted) :
    ReadSupport (code.execute environment R state) read claim := by
  obtain ⟨record, execute, sound⟩ := certified
  let After := services.HiddenState × (H × code.Path)
  let update (original : Store ctx × (services.HiddenState × H)) : Store ctx × After :=
    let next := record (original.1, original.2.1)
    (next.1.1, (next.1.2, (original.2.2, next.2)))
  have equation : code.execute environment R state = state.mapClassical update := execute R state
  have program := congrArg
    (fun returned : State ctx R After => ReadSupport returned read claim) equation
  apply program.mpr
  exact records_certify_read state update read claim inferInstance
    (fun original live => sound (original.1, original.2.1) (legal original live))

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma stored_verifier_certifies_candidate
    {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat} {services : ClassicalOracleModel}
    (witness : Input.Witness w scalarWidth)
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (sample : CInputRef ctx (.fixedVector ((scalarWidth + 4) + (scalarWidth + 4)) (.finite 2)))
    (ports : VerificationPorts ctx w scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    {R : Register} {H : Type} [Fintype H] (state : State ctx R (services.HiddenState × H))
    (free : Nearest.storedCheckFree (model := StoredWordInput.model services) input
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted)
    (admitted : ReadSupport state input (Input.valid witness)) :
    ActualVerifierCertifies witness input sample ports environment state :=
  execute_certified_record (candidateVerifier input sample ports (services := services)) environment
    input (Input.valid witness) (verifiedCandidateRead ports) (CertifiedCandidate witness)
    (verifier_record_certifies witness input sample ports environment free) state admitted

end

end Sampling
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
