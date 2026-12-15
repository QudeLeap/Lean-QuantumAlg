/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Count every actual leaf and parallel node of a stored native layer -/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

variable {gates : GateModel} {oracles : OracleModel}
  {count : Nat} {ambient : QuantumLayout count}

private lemma nativeLayer_body_size (applications : List (GateModel.Application gates ambient))
    (separate : applications.Pairwise (fun first second =>
      Disjoint first.embedding.selection second.embedding.selection)) :
    (buildNativeLayer (oracles := oracles) applications separate).val.body.size =
      2 * applications.length + 1 := by
  induction applications with
  | nil => rfl
  | cons first rest ih =>
      change 1 + 1 +
        (buildNativeLayer (oracles := oracles) rest
          (List.pairwise_cons.mp separate).2).val.body.size = _
      rw [ih, List.length_cons]
      omega

/-- The actual full layer retains all disjoint children and its outer physical embedding. -/
lemma nativeLayer_size (applications : List (GateModel.Application gates ambient))
    (separate : applications.Pairwise (fun first second =>
      Disjoint first.embedding.selection second.embedding.selection)) :
    (nativeLayer (oracles := oracles) applications separate).size =
      2 * applications.length + 2 := by
  rw [nativeLayer, LayerPart.program, unitaryCircuit_embed_size, nativeLayer_body_size]
  omega

end

end QuantumAlg.UnitaryCircuit
