/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Verification
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Core.Execution.Restart.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Retained.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Size
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources

/-! # Common syntax accounting for both checked layouts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window Query.Sparse.Source

variable {base prepared live : RuntimeCtx .quantum}
  {capacity scalarWidth : Nat} {services : ClassicalOracleModel}

private lemma sequence_size_step {a b head tail n : Nat}
    (step : a ≤ head) (rest : b ≤ 1 + n + tail) :
    1 + a + b ≤ 1 + (n + 1) + (head + tail) := by omega

private lemma sequence_static_size_le {width : Nat}
    (step : WindowIndex width → Circuit (StoredWordInput.model services) live live)
    (limit : WindowIndex width → Nat) (bounded : ∀ i, (step i).size ≤ limit i)
    (indices : List (WindowIndex width)) :
    (sequenceCode step indices).size ≤ 1 + indices.length + (indices.map limit).sum := by
  induction indices with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    exact sequence_size_step (bounded head) ih

private lemma opening_static_size
    (prepare : Circuit (StoredWordInput.model services) base prepared)
    (input : CInputRef prepared (Input.shape capacity scalarWidth))
    (step : WindowIndex (scalarWidth + 4) →
      Circuit (StoredWordInput.model services) (retainedResults prepared scalarWidth)
        (retainedResults prepared scalarWidth)) :
    (checkedOpening prepare input step).size =
      prepare.size + (sequenceCode step (schedule (scalarWidth + 4))).size +
        1218 * (scalarWidth + 4) + 274 := by
  simp only [checkedOpening, Circuit.circuit_seq_size, Circuit.reserved_results_static_size,
    first_verifier_static_size]
  omega

private lemma pending_static_size
    (reload : Circuit (StoredWordInput.model services) live live)
    (input : CInputRef live (Input.shape capacity scalarWidth))
    (step : WindowIndex (scalarWidth + 4) → Circuit (StoredWordInput.model services) live live)
    (results : BitPosition (scalarWidth + 4) → CWriteRef live (.finite 2))
    (ports : VerificationPorts live capacity scalarWidth) :
    (checkedPending reload input step results ports).size =
      reload.size + (sequenceCode step (schedule (scalarWidth + 4))).size +
        1214 * (scalarWidth + 4) + 258 := by
  simp only [checkedPending, Circuit.circuit_seq_size,
    CandidateCheck.Native.Nearest.stored_verification_static_size]
  omega

private lemma checked_sequence_static_size {count : Nat}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (ports : VerificationPorts live capacity scalarWidth)
    (later : Nat) :
    (checkedPositive first pending physical same reset ports later).code.size =
      3 + first.size + later * (pending.size + 3) +
        ((fullBankReset physical same reset services).seq
          (packCheckedOutput services ports)).size :=
  Circuit.expanded_retry_size first pending
    ((fullBankReset physical same reset services).seq (packCheckedOutput services ports))
    (.storage ports.accepted.toCStorageRef) later

private lemma checked_total_le {n m total used k : Nat}
    (size : total = k + used) (terminal : used ≤ 6 + 8 * n) (same : n = m) :
    total ≤ k + (6 + 8 * m) := by
  subst m
  exact size.le.trans (Nat.add_le_add_left terminal k)

private lemma checked_run_static_size_le {count : Nat}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (ports : VerificationPorts live capacity scalarWidth)
    (later : Nat) :
    (checkedPositive first pending physical same reset ports later).code.size ≤
      3 + first.size + later * (pending.size + 3) + (6 + 8 * count) := by
  exact checked_total_le
    (checked_sequence_static_size first pending physical same reset ports later)
    (cleanup_pack_static_size_le services physical same reset ports)
    (live.quantumLayout.wires_length.symm.trans
      ((congrArg List.length same).symm.trans physical.toQuantum.wires_length))

private lemma checked_small_static_size (capacity scalarWidth : Nat)
    (bank : Circuit (StoredWordInput.model services) base prepared)
    (transport : ClassicalWorkspace.Transport base prepared)
    (answer : CInputRef base (retryOutputShape scalarWidth)) :
    (checkedSmallTail capacity scalarWidth bank transport answer).size =
      bank.size + 4 * (scalarWidth + 4) + 23 := by
  have five : (verificationShapes capacity scalarWidth).length = 5 := rfl
  have retain (ctx : RuntimeCtx .quantum) :
      (retainRetryOutput services ctx scalarWidth).size = 1 := rfl
  simp only [checkedSmallTail, Circuit.circuit_seq_size, Circuit.reserved_results_static_size,
    RetainedCells.allocate_size, five, retain, SmallOrder.Output.transfer_size]
  omega

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
