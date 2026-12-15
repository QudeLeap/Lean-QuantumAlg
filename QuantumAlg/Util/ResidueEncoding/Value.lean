/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all Mathlib.Data.Fin.Basic

/-! # Finite values from additive modular readouts. -/

noncomputable section

namespace QuantumAlg

lemma fin_add_mod_value_chain {limit : Nat} {actual initial value expected : Fin limit}
    {selected modulus fieldModulus : Nat}
    (numeric : actual.val = (selected + initial.val) % modulus)
    (read : initial = value) (same : modulus = fieldModulus)
    (stored : (selected + value.val) % fieldModulus = expected.val) : actual = expected := by
  apply Fin.ext
  exact numeric.trans ((congrArg (fun word : Fin limit =>
    (selected + word.val) % modulus) read).trans
      ((congrArg (fun divisor : Nat => (selected + value.val) % divisor) same).trans stored))

end QuantumAlg

end
