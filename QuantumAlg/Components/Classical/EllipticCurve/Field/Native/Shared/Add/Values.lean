/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.RuntimeValues

/-!
# Complete canonical sums from the real stored modulus

The existing paid addition record writes the canonical modular sum when its
actual input p-word represents the specification. Both operands remain raw
finite words, and the destination may alias either operand.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {width : Nat}

/-- The actual fitted-p addition value agrees with the original total finite modular expression. -/
lemma addValue_eq_modular_sum (spec : ModulusSpec width)
    (left right : CShape.Word width) (modulus : CShape.Word (width + 1))
    (represents : modulus.toNat = spec.modulus) :
    addValue left right modulus =
      CShape.wordOfNat width ((left.toNat + right.toNat) % spec.modulus) := by
  apply value_word_eq
  have positive : 0 < modulus.toNat := by
    rw [represents]
    exact modulusSpec_modulus_pos spec
  have fits : modulus.toNat ≤ 2 ^ width := by
    rw [represents]
    exact spec.le_capacity
  have actual := addValue_toNat left right modulus positive fits
  rw [represents] at actual
  have fitted : (left.toNat + right.toNat) % spec.modulus < 2 ^ width :=
    lt_of_lt_of_le (Nat.mod_lt _ (modulusSpec_modulus_pos spec)) spec.le_capacity
  exact actual.trans (Nat.mod_eq_of_lt fitted).symm

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Actual stored-p addition overwrites only its original caller destination. -/
lemma runtimeAddStep_store (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (represents : (store.read modulus).toNat = spec.modulus) :
    (addIntoWordStep (environment := environment) left right modulus output store).1 =
      store.write output (CShape.wordOfNat width
        (((store.read left).toNat + (store.read right).toNat) % spec.modulus)) := by
  rw [sharedAddIntoWordStep_store, addValue_eq_modular_sum spec _ _ _ represents]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
