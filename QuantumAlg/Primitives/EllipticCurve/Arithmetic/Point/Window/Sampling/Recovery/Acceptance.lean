/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery
import all QuantumAlg.Core.Execution.Instrument.Observation.Monotone

/-! # Inclusion of the actual measured Fourier event in the paid verification event -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution FullRange ClassicalAlgorithms.Modular ClassicalAlgorithms.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open ClassicalRoutines.EllipticCurve
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

attribute [local instance] Classical.decEq Classical.propDecidable

/-- Read the Fourier event directly from the complete actual chronological Store. -/
def recoverableOutcomeEvent {ctx : RuntimeCtx .quantum} {width order : Nat}
    (secret : ZMod order) (results : BitPosition width → CWriteRef ctx (.finite 2))
    (store : Store ctx) : Bool :=
  decide (recoverableWindow width secret (recoveryBranch results store))

/-- Exactly the certified eligibility predicate of the actual paid nearest verifier. -/
def verifiedOutcomeEvent {ctx : RuntimeCtx .quantum} {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) (modulus : ModulusSpec (scalarWidth + 4))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))
    (store : Store ctx) : Bool :=
  decide (instanceSampleAccepted witness modulus (store.read (pairedRecoveryInput results)))

/-- Original recoverable window outcomes imply paid verification on the same record. -/
lemma recoverableOutcomeEvent_implies_verified {ctx : RuntimeCtx .quantum}
    {capacity scalarWidth : Nat} (witness : Input.Witness capacity scalarWidth)
    (modulus : ModulusSpec (scalarWidth + 4))
    (sameOrder : modulus.modulus = witness.instanceData.subgroupOrder)
    (input : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))
    (store : Store ctx) (success : recoverableOutcomeEvent input.secret results store = true) :
    verifiedOutcomeEvent witness modulus results store = true := by
  have recoverable : recoverableWindow (scalarWidth + 4) input.secret
      (recoveryBranch results store) := of_decide_eq_true success
  apply decide_eq_true
  exact pairedRecoveryInput_sampleAccepted witness modulus sameOrder input results store recoverable

/-- The paid verifier's eligibility event contains the actual measured recovery event. -/
lemma pairedRecoveryInput_recoverable_weight_le {ctx : RuntimeCtx .quantum}
    {capacity scalarWidth : Nat} (witness : Input.Witness capacity scalarWidth)
    (modulus : ModulusSpec (scalarWidth + 4))
    (sameOrder : modulus.modulus = witness.instanceData.subgroupOrder)
    (input : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) :
    state.effectWeight (fun record =>
      recordEventEffect _ (recoverableOutcomeEvent input.secret results) record.1) ≤
      state.effectWeight (fun record =>
        recordEventEffect _ (verifiedOutcomeEvent witness modulus results) record.1) :=
  recordEvent_effectWeight_mono state _ _ (fun record =>
    recoverableOutcomeEvent_implies_verified witness modulus sameOrder input results record.1)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
