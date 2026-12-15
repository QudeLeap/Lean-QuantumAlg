/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Select
import Init.Data.List.Find

/-! # The exact first active position read by the stored selection tree -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskSelection

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {count : Nat}

/-- The real selected operator is the original first retained flag's fixed operator. -/
lemma operator_eq_find (flags : Fin count → CInputRef ctx .bit)
    (chosen : Fin count → Store ctx → UnitaryOperator ctx.register)
    (empty : Store ctx → UnitaryOperator ctx.register) (store : Store ctx)
    (positions : List (Fin count)) :
    operator flags chosen empty store positions =
      match positions.find? (fun index => (store.read (flags index)).toBool) with
      | none => empty store
      | some index => chosen index store := by
  induction positions with
  | nil => rfl
  | cons index tail ih =>
      rw [operator, List.find?_cons]
      cases active : (store.read (flags index)).toBool
      · simpa only [Bool.false_eq_true, ite_false] using ih
      · simp only [ite_true]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskSelection
