/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Coordinates

/-! # The actual first verifier retains only classical cells and instructions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

variable {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
  (services : ClassicalOracleModel) (input : CInputRef ctx (Input.shape w scalarWidth))
  (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))

private abbrev verificationAllocation :=
  RetainedCells.allocate (model := StoredWordInput.model services) ctx
    (verificationShapes w scalarWidth)

private abbrev completeVerification :
    Circuit (StoredWordInput.model services) (verificationContext ctx w scalarWidth)
      (verificationContext ctx w scalarWidth) :=
  let transport := verificationTransport ctx w scalarWidth
  let ports := verificationPorts ctx w scalarWidth
  CandidateCheck.Native.Nearest.recoverAndVerifyStored (model := StoredWordInput.model services)
    (transport.liftInput input) (pairedRecoveryInput (fun position =>
      transport.liftWrite (results position))) ports.inverseSuccess ports.candidate
    ports.reconstruction ports.scalarResult ports.accepted

private lemma verification_alloc_pool_empty
    (path : (verificationAllocation (ctx := ctx) (w := w)
      (scalarWidth := scalarWidth) services).Path) :
    (verificationAllocation (ctx := ctx) (w := w) (scalarWidth := scalarWidth) services
      ).resourcePool path = 0 := by
  unfold Circuit.resourcePool
  rw [RetainedCells.allocate_eventTrace]
  rfl

private lemma retained_verifier_count_zero (event : Resource.Event (StoredWordInput.model services))
    (nonclassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (verifyRetainedOutcomes services input results).Path) :
    ResourcePool.count event
      ((verifyRetainedOutcomes services input results).resourcePool path) = 0 := by
  let reserve := verificationAllocation (ctx := ctx) (w := w) (scalarWidth := scalarWidth) services
  let verify := completeVerification services input results
  have empty : reserve.resourcePool path.1 = 0 := verification_alloc_pool_empty services path.1
  have checked : ResourcePool.count event (verify.resourcePool path.2) = 0 :=
    CandidateCheck.Native.Nearest.stored_checker_count_zero event nonclassical _ _ _ _ _ _ _ path.2
  exact (Circuit.resourcePool_count_seq reserve verify event path).trans
    ((congrArg₂ Nat.add (congrArg (ResourcePool.count event) empty) checked).trans (by simp))


end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
