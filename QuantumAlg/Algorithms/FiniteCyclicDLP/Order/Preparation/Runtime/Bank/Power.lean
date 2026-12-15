/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Original
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Inputs
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Power

/-! # Actual one and power-of-two preparation use only the original low Hadamards -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (captured : bank.InputLayout) (prefixLayout : bank.PrefixLayout)
    (environment : oracles.Interpretation) (store : Store ctx)

include captured prefixLayout in
private lemma power_initialX_identity (exponent : Nat) (fits : 2 ^ exponent < 2 ^ (width + 1))
    (word : (store.read (readWord bank.order)).toNat = 2 ^ exponent) :
    bank.initialXOperator environment (bank.seededStore (oracles := oracles) store) = 1 := by
  let scanned := bank.seededStore (oracles := oracles) store
  have stored := bank.classical_slotValues (oracles := oracles) captured store word
  rw [bank.initialX_eq_original_word environment prefixLayout (powerPositive exponent) fits
    scanned stored]
  have empty : ∀ (ops : Fin (OrderExpansion.canonical (2 ^ exponent)
      (powerPositive exponent)).gaps → UnitaryOperator ctx.register), List.ofFn ops = [] := by
    intro ops
    apply List.eq_nil_iff_length_eq_zero.mpr
    rw [List.length_ofFn, power_has_no_gaps]
  rw [empty]
  rfl

include captured prefixLayout in
/-- A power of two follows the same compiled path, selecting just the old parallel low-H layer. -/
lemma Bank.operator_power (exponent : Nat) (fits : 2 ^ exponent < 2 ^ (width + 1))
    (word : (store.read (readWord bank.order)).toNat = 2 ^ exponent) :
    bank.operator environment store =
      Gate.maskedProduct ctx.quantumLayout oracles Gate.HOp bank.position bank.qubit
        (fun index => decide (index.val < exponent)) environment := by
  let scanned := bank.seededStore (oracles := oracles) store
  let ready := (bank.initialXRecord (oracles := oracles) scanned).1
  have stored := bank.classical_slotValues (oracles := oracles) captured store word
  have retained := bank.initialX_slotValues (oracles := oracles) prefixLayout scanned stored
  have noX := power_initialX_identity bank captured prefixLayout environment store exponent
    fits word
  have noGap := bank.gapOperator_eq_one (powerPositive exponent) fits (power_has_no_gaps exponent)
    prefixLayout.operands environment ready retained
  change (gapOperator bank environment ready * bank.lowHadamards.operator environment ready) *
    bank.initialXOperator environment scanned = _
  rw [noGap, noX, one_mul, mul_one,
    bank.lowHadamard_sourceMask captured prefixLayout environment store
      (powerPositive exponent) word,
    power_first]

include captured prefixLayout in
/-- Reading order one keeps the whole native register fixed. -/
lemma Bank.operator_one (word : (store.read (readWord bank.order)).toNat = 1) :
    bank.operator environment store = 1 := by
  have fits : 2 ^ 0 < 2 ^ (width + 1) := by
    change 1 < 2 ^ (width + 1)
    exact Nat.one_lt_pow (by omega) (by decide)
  rw [bank.operator_power captured prefixLayout environment store 0 fits word]
  unfold Gate.maskedProduct
  simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
  have identityFold (count : Nat) :
      (List.ofFn (fun _ : Fin count => (1 : UnitaryOperator ctx.register))).foldr
        (fun item later => later * item) 1 = 1 := by
    induction count with
    | zero => rfl
    | succ count ih => simp only [List.ofFn_succ, List.foldr_cons, ih, mul_one]
  exact identityFold (width + 1)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
