/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Size

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Run
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Retained.Size
import all QuantumAlg.Core.Execution.Restart.Size

/-! # Both stored branches count even when the order excludes one of them -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

private lemma switched_size {model : ExecutionModel}
    {pre tested loaded done saved post : RuntimeCtx model.kind}
    (steps : Circuit model pre tested) (flag : CInputRef tested .bit)
    (small : Circuit model tested post) (load : Circuit model tested loaded)
    (windows : Circuit model loaded done) (check : Circuit model done saved)
    (retry : Circuit model saved saved) (finish : Circuit model saved post) :
    (steps.seq (.ifBit flag small ((((load.seq windows).seq check).seq retry).seq finish))).size =
      (((((steps.seq load).seq windows).seq check).seq retry).seq finish).size +
        small.size + 1 := by
  simp only [Circuit.circuit_seq_size, Circuit.circuit_ifBit_size]
  omega

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)
  (source : CInputRef base (Input.shape capacity scalarWidth))

private lemma scan_tail_static_size :
    (scanTail base capacity scalarWidth empty services).size = 4 * (scalarWidth + 4) + 24 := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := scanBank base capacity scalarWidth empty services
  let lift := Factory.Prepared.transport base capacity scalarWidth rows empty
  let result := scanOutput base capacity scalarWidth
  have count : bank.size = 1 := rfl
  exact (checked_small_static_size capacity scalarWidth bank lift result).trans (by
    rw [count]
    omega)

private lemma hybrid_zero_static_size :
    (hybridRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source 0).code.size = 1 := rfl

/-- The tested prefix occurs exactly once in the two-way program. -/
private lemma hybrid_positive_static_size (later : Nat) :
    (hybridRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source (later + 1)).code.size =
      (scopedPositiveRetry base capacity scalarWidth empty params within odd nontrivial
        services reflection source later).code.size + (4 * (scalarWidth + 4) + 24) + 1 := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let load := Factory.Prepared.prepareAndLoad base capacity scalarWidth rows empty services
  let windows := scopedMeasuredContinuation base capacity scalarWidth empty params within odd
    nontrivial services reflection
  let check := verifyRetainedOutcomes services
    (originalRetainedRead base capacity scalarWidth empty source)
    (roundResults base capacity scalarWidth empty)
  let retry := Circuit.forRange later (fun _ =>
    scopedLaterRound base capacity scalarWidth empty params within odd nontrivial services
      reflection source)
  let finish := actualRetryTail base capacity scalarWidth empty (services := services)
  rw [← scan_tail_static_size base capacity scalarWidth empty services]
  exact switched_size (testedOrder base capacity scalarWidth services source)
    (scanFlag base capacity scalarWidth) (scanTail base capacity scalarWidth empty services)
    load windows check retry finish

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
