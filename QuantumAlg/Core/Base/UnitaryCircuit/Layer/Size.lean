/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static size of the actual compact native layer -/

namespace QuantumAlg.UnitaryCircuit

variable {gates : GateModel} {oracles : OracleModel} {count : Nat}
  {ambient : QuantumLayout count}

/-- Every native leaf and parallel node is stored beneath the final placement. -/
public lemma nativeLayer_size (applications : List (GateModel.Application gates ambient))
    (separate : applications.Pairwise (fun first second =>
      Disjoint first.embedding.selection second.embedding.selection)) :
    (nativeLayer (oracles := oracles) applications separate).size =
      2 * applications.length + 2 := by
  induction applications with
  | nil => rfl
  | cons first rest ih =>
      let separated := (List.pairwise_cons.mp separate).2
      let body := (buildNativeLayer (oracles := oracles) rest separated).val.body
      have tail := ih separated
      change 1 + body.size = 2 * rest.length + 2 at tail
      change 1 + (1 + 1 + body.size) = 2 * (rest.length + 1) + 2
      omega

end QuantumAlg.UnitaryCircuit
