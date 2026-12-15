/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Oracle.Placement.Construction

/-!
# Equality of positioned and directly embedded query occurrences
-/

namespace QuantumAlg.OracleModel.Application

/-- A position constructor gives exactly any existing placement with those actual wires. -/
lemma ofPositions_eq_embedding {model : OracleModel} (token : model.Query)
    {count : Nat} {target : QuantumLayout count}
    (placement : (model.signature token).Placement)
    (embedding : QuantumLayout.Embedding placement.layout target)
    (dimensions : ∀ index, (target.wire (embedding.position index)).dimension =
      (model.signature token).dimension index) :
    ofPositions model token target embedding.position dimensions =
      (⟨⟨token, placement⟩, embedding⟩ : Application model target) := by
  rcases placement with ⟨⟨wire, injective⟩, dimensionsMatch⟩
  rcases embedding with ⟨position, positions⟩
  have wireFunction : wire = fun index => target.wire (position index) :=
    funext fun index => (positions index).symm
  subst wire
  rfl

end QuantumAlg.OracleModel.Application
