/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Stored
import all QuantumAlg.Core.Execution.Circuit.Switch.Size
import Lean.Elab.Tactic.Omega

/-! # Complete static size of fixed stored phase arms -/

namespace QuantumAlg.EncodedBit.Word.PhaseCorrection.Stored

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {allowAllocation : Bool} {width : Nat}
  (result : CInputRef ctx (.fixedVector width (.finite 2)))
  (correction : Fin width → UnitaryCircuit gates oracles ctx.quantumLayout)

/-- The bound includes the comparison and both fixed native arms for every retained cell. -/
lemma code_size_le (limit : Nat) (identityFits : 1 ≤ limit)
    (bounded : ∀ index, (correction index).size ≤ limit) (positions : List (Fin width)) :
    (code (operations := operations) (services := services)
      (allowAllocation := allowAllocation) result correction positions).size ≤
      2 + (2 * limit + 4) * positions.length := by
  induction positions with
  | nil => exact Nat.le_refl _
  | cons index rest ih =>
      let branches (value : Fin 2) :
          Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
        .unitary (atValue correction index value)
      have each (value : Fin 2) : (branches value).size ≤ 1 + limit := by
        change 1 + (atValue correction index value).size ≤ 1 + limit
        unfold atValue
        split
        · exact Nat.add_le_add_left (bounded index) 1
        · exact Nat.add_le_add_left identityFits 1
      have head := Circuit.switch_size_le
        (model := .quantum gates oracles operations services) (pre := ctx) (post := ctx)
        (allowAllocation := allowAllocation) (dimension := 2)
        (.vectorGet result index) branches (1 + limit) each
      change (position result correction index).size ≤ 1 + 2 * (1 + limit) at head
      change 1 + (position result correction index).size +
        (code result correction rest).size ≤ _
      simp only [List.length_cons, Nat.mul_succ]
      omega

end

end QuantumAlg.EncodedBit.Word.PhaseCorrection.Stored
