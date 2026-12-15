/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Acceptance
import all QuantumAlg.Core.Execution.State.Support

/-! # Accepted candidate soundness on the literal retained verifier execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling

noncomputable section

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open Query.Sparse.Source.PreparedReset QuantumFourierTransform.Semiclassical.Window

private abbrev CheckedCandidateShape (scalarWidth : Nat) :=
  CShape.product .bit (.unsignedWord (scalarWidth + 4))

private def verifiedCandidateRead {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (ports : VerificationPorts ctx w scalarWidth) :
    CInputRef ctx (CheckedCandidateShape scalarWidth) :=
  .product (.storage ports.accepted.toCStorageRef) (.storage ports.candidate.toCStorageRef)

private def CertifiedScalar {w scalarWidth : Nat}
    (witness : Input.Witness w scalarWidth) (selected : Nat) : Prop :=
  selected < witness.instanceData.subgroupOrder ∧
    selected • witness.instanceData.basePoint.toMathlib = witness.instanceData.targetPoint.toMathlib

private def CertifiedCandidate {w scalarWidth : Nat}
    (witness : Input.Witness w scalarWidth) (value : (CheckedCandidateShape scalarWidth).Value) :
    Prop :=
  value.first.toBool = true → CertifiedScalar witness value.second.toNat

private lemma records_certify_read {ctx : RuntimeCtx .quantum} {R : Register}
    {H K : Type} [Fintype H] [Fintype K] {shape : CShape}
    (state : State ctx R H) (record : Store ctx × H → Store ctx × K)
    (read : CInputRef ctx shape) (claim : shape.Value → Prop)
    (decision : DecidableEq (Store ctx × K))
    (verified : ∀ prior, 0 < (state.block prior).mass → claim ((record prior).1.read read)) :
    ReadSupport (@ExecutionState.mapClassical _ _ _ _ _ decision state record) read claim := by
  intro returned positive
  obtain ⟨earlier, same, live⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _
      state record returned).mp positive
  exact (congrArg (fun entry => claim (entry.1.read read)) same) ▸ verified earlier live

section Verifier

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat} {services : ClassicalOracleModel}
  (witness : Input.Witness w scalarWidth)
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (sample : CInputRef ctx (.fixedVector ((scalarWidth + 4) + (scalarWidth + 4)) (.finite 2)))
  (ports : VerificationPorts ctx w scalarWidth)
  (environment : (StoredWordInput.model services).Environment)
  {R : Register} {History : Type} [Fintype History]
  (state : State ctx R (services.HiddenState × History))

private abbrev candidateVerifier :=
  Nearest.recoverAndVerifyStored (model := StoredWordInput.model services) input sample
    ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted

private def ActualVerifierCertifies : Prop :=
  ReadSupport ((candidateVerifier input sample ports (services := services)).execute
    environment R state) (verifiedCandidateRead ports) (CertifiedCandidate witness)

end Verifier

end

end Sampling
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
