/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # Literal optional output from the actual finite window attempts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

private def packCheckedOutput {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat}
    (services : ClassicalOracleModel) (ports : VerificationPorts ctx width scalarWidth) :
    Circuit (StoredWordInput.model services) ctx (retryOutputContext ctx scalarWidth) :=
  let shape := retryOutputShape scalarWidth
  let key := ctx.canonicalFreshKey
  let accepted := (CInputRef.storage ports.accepted.toCStorageRef).underRetained key shape
    ctx.canonicalFreshKey_fresh
  let selected := (CInputRef.storage ports.candidate.toCStorageRef).underRetained key shape
    ctx.canonicalFreshKey_fresh
  (retainRetryOutput services ctx scalarWidth).seq
    (BitWord.instruction (execution := StoredWordInput.model services)
      (.packOption (retryOutputContext ctx scalarWidth) (.product accepted selected)
        (retryOutputRef ctx scalarWidth)))

end

end Sampling.Recovery

namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) (services : ClassicalOracleModel)

private def sparseRetryOutputContext : Nat → RuntimeCtx .quantum
  | 0 => retryOutputContext base scalarWidth
  | _ + 1 => retryOutputContext (RetryContext base capacity scalarWidth empty) scalarWidth

/-- The positive branch uses the original cells through the final cleanup and paid optional pack. -/
private def sparsePositiveRetryRun (input : CInputRef base (Input.shape capacity scalarWidth))
    (laterCount : Nat) :
    AlgorithmRun (StoredWordInput.model services) base
      (retryOutputContext (RetryContext base capacity scalarWidth empty) scalarWidth)
      (retryOutputShape scalarWidth) :=
  let ctx := RetryContext base capacity scalarWidth empty
  let attempts := sparseVerifiedRetries base capacity scalarWidth empty params within odd
    nontrivial services input laterCount
  let terminal := fullBankReset (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
    (retryResetResult base capacity scalarWidth empty) services
  let pack := packCheckedOutput services (retryVerification base capacity scalarWidth empty)
  ⟨attempts.seq (terminal.seq pack),
    Output.all _ (.read (.storage (retryOutputRef ctx scalarWidth).toCStorageRef))⟩

/-- The literal zero count executes just one result retention and no quantum attempt. -/
private def sparseRetryRun (input : CInputRef base (Input.shape capacity scalarWidth)) :
    (count : Nat) → AlgorithmRun (StoredWordInput.model services) base
      (sparseRetryOutputContext base capacity scalarWidth empty count)
      (retryOutputShape scalarWidth)
  | 0 => emptyRetryRun services base scalarWidth
  | laterCount + 1 => sparsePositiveRetryRun base capacity scalarWidth empty params within odd
      nontrivial services input laterCount

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
