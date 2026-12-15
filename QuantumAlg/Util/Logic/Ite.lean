/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Init

/-! # Equivalent decisions preserve conditional values. -/

universe u

noncomputable section

namespace QuantumAlg

lemma ite_decisions_irrel {Value : Type} {proposition : Prop}
    (first second : Decidable proposition) (yes no : Value) :
    @ite Value proposition first yes no = @ite Value proposition second yes no :=
  congrArg (fun decision : Decidable proposition => @ite Value proposition decision yes no)
    (Subsingleton.elim first second)

end QuantumAlg

namespace QuantumAlg

lemma ite_congr_with_decisions {Carrier : Sort u} (condition : Prop)
    (leftDecision rightDecision : Decidable condition) (left right otherwise : Carrier)
    (same : left = right) :
    @ite Carrier condition leftDecision left otherwise =
      @ite Carrier condition rightDecision right otherwise := by
  have decisions : leftDecision = rightDecision := Subsingleton.elim _ _
  cases decisions
  exact congrArg (fun value => @ite Carrier condition leftDecision value otherwise) same

end QuantumAlg

end
