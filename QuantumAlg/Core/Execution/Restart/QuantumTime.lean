/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Time

/-! # Time of the original conditional retry and mandatory terminal suffix -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {model : ExecutionModel} {initial live final : RuntimeCtx model.kind}

private lemma pending_quantumTime_le (accepted : CInputRef live .bit)
    (paid : Circuit model live live) (limit : Nat)
    (bound : ∀ path, paid.quantumTime path ≤ limit)
    (path : (Circuit.ifBit accepted (.id live) paid).Path) :
    (Circuit.ifBit accepted (.id live) paid).quantumTime path ≤ limit := by
  change Unit ⊕ paid.Path at path
  cases path with
  | inl acceptedPath => exact Nat.zero_le _
  | inr paidPath => exact bound paidPath

private lemma repeated_quantumTime_le (body : Circuit model live live)
    (limit : Nat) (bound : ∀ path, body.quantumTime path ≤ limit)
    (count : Nat) (path : (Circuit.forRange count fun _ => body).Path) :
    (Circuit.forRange count fun _ => body).quantumTime path ≤ count * limit := by
  induction count with
  | zero => exact (Circuit.quantumTime_id live path).trans_le (Nat.zero_le _)
  | succ count ih =>
    have serial := Circuit.quantumTime_seq body
      (Circuit.forRange count fun _ => body) path.1 path.2
    exact serial.le.trans ((Nat.add_le_add (bound path.1) (ih path.2)).trans_eq
      (by rw [Nat.succ_mul, Nat.add_comm]))

private lemma positive_retry_quantumTime_le (accepted : CInputRef live .bit)
    (paid : Circuit model live live) (first : Circuit model initial live)
    (terminal : Circuit model live final) (laterCount : Nat)
    (firstLimit paidLimit terminalLimit : Nat)
    (firstBound : ∀ path, first.quantumTime path ≤ firstLimit)
    (paidBound : ∀ path, paid.quantumTime path ≤ paidLimit)
    (terminalBound : ∀ path, terminal.quantumTime path ≤ terminalLimit) :
    let remaining := Circuit.forRange laterCount fun _ => Circuit.ifBit accepted (.id live) paid
    ∀ path : ((first.seq remaining).seq terminal).Path,
      ((first.seq remaining).seq terminal).quantumTime path ≤
        (firstLimit + laterCount * paidLimit) + terminalLimit := by
  intro remaining path
  have later := repeated_quantumTime_le (Circuit.ifBit accepted (.id live) paid) paidLimit
    (pending_quantumTime_le accepted paid paidLimit paidBound) laterCount path.1.2
  have tried := (Circuit.quantumTime_seq first remaining path.1.1 path.1.2).le.trans
    (Nat.add_le_add (firstBound path.1.1) later)
  exact (Circuit.quantumTime_seq (first.seq remaining) terminal path.1 path.2).le.trans
    (Nat.add_le_add tried (terminalBound path.2))

end

end QuantumAlg.Circuit
