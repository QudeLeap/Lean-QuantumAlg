/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output

/-! # Native preparations of the actual positive-round scoped P-256 run -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalWorkspace ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

private abbrev ScopedRetryOutput (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) :=
  retryOutputContext (RetryContext base 256 256 empty) 256

private lemma p256ScopedRetryOutput_wires (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) :
    (Arithmetic.Point.Window.Factory.Prepared.layout 256).toQuantum.wires =
      (ScopedRetryOutput base empty).quantumLayout.wires :=
  output_wires base 256 256 empty

/-- The original bank is prepared exactly once across all paths of a positive-count run. -/
private lemma p256ScopedRetryRun_preparations (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape 256 256)) (laterCount : Nat) :
    let code := (p256ScopedRetryRun base empty services input (laterCount + 1)).code
    ∀ path : code.Path, (code.eventTrace path).countP Resource.Event.isPreparation = 854 :=
  preparations base 256 256 empty services
    (p256ScopedRetryRun base empty services input (laterCount + 1)).code commonBank_width

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
