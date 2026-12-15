/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Persistent
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Persistent.Embedding
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Retained
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Batch
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Stored syntax of the original interleaved sampling and checking tail -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native

open Execution ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

omit [BitWord.Selected model] in
/-- Each of the seven actual retained cells has one node, with six sequencing nodes. -/
private lemma retainPersistent_size :
    (retainPersistent (model := model) ctx width scalarWidth).size = 13 := rfl

/-- The final option includes allocation, packing and their sequencing node. -/
private lemma packBatchResult_size :
    (packBatchResult (model := model) ctx width scalarWidth).size = 3 := rfl

/-- The exact original interleaving charges the sampler embedding, both round components,
all range sequencing, the seven retained cells, and the terminal pack. -/
lemma sampledRecoveryTail_size_le (sampleCode : Circuit model ctx ctx false)
    (count : Nat) (curve : CurveSpec width) (modulus : ModulusSpec scalarWidth)
    (sample : CInputRef ctx (.fixedVector (scalarWidth + scalarWidth) (.finite 2)))
    (base target : CInputRef ctx (PointShape width)) (sampleBound attemptBound : Nat)
    (sampleSize : sampleCode.size ≤ sampleBound)
    (attemptSize : (persistentAttempt (model := model) curve modulus sample base target).size ≤
      attemptBound) :
    (sampledRecoveryTail sampleCode count curve modulus sample base target).size ≤
      19 + count * (sampleBound + attemptBound + 3) := by
  have rounds : (sampledAttempts sampleCode count curve modulus sample base target).size ≤
      1 + count * (sampleBound + attemptBound + 3) := by
    change (Circuit.forRange count (fun _ =>
      sampledAttempt sampleCode curve modulus sample base target)).size ≤ _
    have step : (sampledAttempt sampleCode curve modulus sample base target).size ≤
        sampleBound + attemptBound + 2 := by
      rw [sampledAttempt, Circuit.circuit_seq_size, sampleUnderPersistent,
        Circuit.circuit_embed_size]
      omega
    exact Circuit.forRange_size_le count (sampleBound + attemptBound + 2) _ (fun _ => step)
  rw [sampledRecoveryTail, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    retainPersistent_size, packBatchResult_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native
