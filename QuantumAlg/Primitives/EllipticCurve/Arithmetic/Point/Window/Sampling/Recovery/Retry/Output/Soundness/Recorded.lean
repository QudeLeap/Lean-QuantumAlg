/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Candidate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier

/-! # The real verification record provides the accepted candidate support premise -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private def CertifiedStoreRecord {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {InputShape ReadShape : CShape}
    (code : Circuit model ctx ctx) (environment : model.Environment)
    (input : CInputRef ctx InputShape) (admitted : InputShape.Value → Prop)
    (read : CInputRef ctx ReadShape) (claim : ReadShape.Value → Prop) : Prop :=
  ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
    (∀ (R : Register) {H : Type} [Fintype H]
      (state : State ctx R (model.HiddenState × H)),
      code.execute environment R state = state.mapClassical (fun original =>
        let next := record (original.1, original.2.1)
        (next.1.1, (next.1.2, (original.2.2, next.2))))) ∧
    ∀ original : Store ctx × model.HiddenState,
      admitted (original.1.read input) → claim ((record original).1.1.read read)

private lemma verifier_record_certifies {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    {services : ClassicalOracleModel}
    (witness : Input.Witness w scalarWidth)
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (sample : CInputRef ctx (.fixedVector ((scalarWidth + 4) + (scalarWidth + 4)) (.finite 2)))
    (ports : VerificationPorts ctx w scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (free : Nearest.storedCheckFree (model := StoredWordInput.model services) input
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted) :
    CertifiedStoreRecord (candidateVerifier input sample ports (services := services)) environment
      input (Input.valid witness) (verifiedCandidateRead ports) (CertifiedCandidate witness) := by
  obtain ⟨record, execute, sound⟩ := Nearest.recoverAndVerifyStored_actualRecord_sound
    (environment := environment) witness input sample ports.inverseSuccess ports.candidate
    ports.reconstruction ports.scalarResult ports.accepted free
  refine ⟨record, execute, ?_⟩
  intro original legal accepted
  exact (sound original legal).2 accepted

end

end Sampling
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
