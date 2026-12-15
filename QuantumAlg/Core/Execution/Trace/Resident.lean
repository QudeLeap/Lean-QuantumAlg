/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Resident classical bounds for sequential stages -/

namespace QuantumAlg.Circuit

noncomputable section

variable {model : ExecutionModel} {pre middle post : RuntimeCtx model.kind}
  {alloc : Bool} {limit cap : Nat}

/-- Bound the classical coordinate of every actual resident peak, including borrowed storage. -/
def ClassicalBound (code : Circuit model pre post alloc) (limit : Nat) : Prop :=
  ∀ path, code.peakResidentSpace path .classicalBits ≤ limit

namespace ClassicalBound

variable {first : Circuit model pre middle alloc} {last : Circuit model middle post alloc}

lemma mono (bound : first.ClassicalBound limit) (larger : limit ≤ cap) :
    first.ClassicalBound cap :=
  fun path => (bound path).trans larger

lemma of_eq {code : Circuit model pre middle alloc} (same : first = code)
    (bound : code.ClassicalBound limit) : first.ClassicalBound limit :=
  same.symm ▸ bound

lemma seq (left : first.ClassicalBound limit) (right : last.ClassicalBound limit) :
    (first.seq last).ClassicalBound limit := by
  intro path
  rw [peakResidentSpace_seq]
  exact Nat.max_le.mpr ⟨left path.1, right path.2⟩

lemma identity (fits : pre.residentSpace .classicalBits ≤ limit) :
    (Circuit.id (model := model) (allowAllocation := alloc) pre).ClassicalBound limit := by
  intro path
  rw [peakResidentSpace_id]
  exact fits

lemma placed (body : Circuit model pre pre false)
    (fits : pre.residentSpace .classicalBits ≤ limit) :
    (Circuit.embed (allowAllocation := alloc) (ContextEmbedding.identity pre) body).ClassicalBound
      limit := by
  intro path
  rw [peakResidentSpace_embed]
  exact fits

end ClassicalBound

end

end QuantumAlg.Circuit
