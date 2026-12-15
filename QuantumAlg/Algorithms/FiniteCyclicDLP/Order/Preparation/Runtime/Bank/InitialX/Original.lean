/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Values
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Physical

/-! # The original initial X actions in their increasing logical order -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

private def initialXEnabled (N bit : Nat) : Bool := N.testBit bit && !decide (N % 2 ^ bit = 0)

private def originalRight {N width : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) (gap : Fin (OrderExpansion.canonical N positive).gaps) :
    Fin (width + 1) := (originalGapPair positive fits gap).2.val

private lemma initialX_filter_eq_original {N width : Nat}
    (positive : 0 < N) (fits : N < 2 ^ (width + 1)) :
    (List.ofFn (id : Fin (width + 1) → _)).filter (fun bit => initialXEnabled N bit.val) =
      List.ofFn (originalRight positive fits) := by
  let earlier : Fin (width + 1) → Fin (width + 1) → Prop := (· < ·)
  let _ : Std.Irrefl earlier := ⟨fun i => lt_irrefl i⟩
  let _ : Std.Antisymm earlier := ⟨fun _ _ less more => False.elim ((not_lt_of_ge more.le) less)⟩
  have traversal : (List.ofFn (id : Fin (width + 1) → _)).Pairwise earlier :=
    List.pairwise_ofFn.mpr (fun _ _ before => before)
  have sourceSorted : (List.ofFn (originalRight positive fits)).Pairwise earlier := by
    refine List.pairwise_ofFn.mpr ?_
    intro first second earlierGap
    exact (OrderExpansion.canonical N positive).ell_strict (by
      change first.val + 1 < second.val + 1
      omega)
  apply (traversal.filter _).eq_of_mem_iff sourceSorted
  intro bit
  rw [List.mem_filter, List.mem_ofFn', List.mem_ofFn', Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨_, enabled⟩
    obtain ⟨gap, atBit⟩ := (initialXFlag_iff_original positive).mp enabled
    exact ⟨gap, Fin.ext atBit⟩
  · rintro ⟨gap, rfl⟩
    exact ⟨⟨_, rfl⟩, (initialXFlag_iff_original positive).mpr ⟨gap, rfl⟩⟩

section Fold

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}

private lemma rangeOperator_eq_static (count : Nat)
    (body : Fin count → Circuit (BankModel width oracles) ctx ctx false)
    (record : ∀ index, Store ctx → Store ctx × (body index).Path)
    (operator : Fin count → Store ctx → UnitaryOperator ctx.register)
    (source : Fin count → UnitaryOperator ctx.register) (invariant : Store ctx → Prop)
    (preserves : ∀ index store, invariant store → invariant (record index store).1)
    (native : ∀ index store, invariant store → operator index store = source index)
    (store : Store ctx) (valid : invariant store) :
    rangeOperator count body record operator store =
      (List.ofFn source).foldr (fun gate later => later * gate) 1 := by
  induction count generalizing store with
  | zero => simp only [rangeOperator, List.ofFn_zero, List.foldr_nil]
  | succ n ih =>
    rw [rangeOperator, List.ofFn_succ, List.foldr_cons, native 0 store valid]
    rw [ih (fun i => body i.succ) (fun i => record i.succ) (fun i => operator i.succ)
      (fun i => source i.succ) (fun i => preserves i.succ) (fun i => native i.succ)
      (record 0 store).1 (preserves 0 store valid)]

end Fold

private lemma strip_idle_X {Index Operator : Type} [Monoid Operator]
    (enabled : Index → Bool) (native : Index → Operator) (positions : List Index) :
    (positions.map (fun i => if enabled i then native i else 1)).foldr
        (fun gate later => later * gate) 1 =
      ((positions.filter enabled).map native).foldr (fun gate later => later * gate) 1 := by
  induction positions with
  | nil => rfl
  | cons first tail ih =>
    cases selection : enabled first <;>
      simp only [List.map_cons, List.filter_cons, List.foldr_cons, selection,
        Bool.false_eq_true, ↓reduceIte, ih, mul_one]

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (environment : oracles.Interpretation)

private def initialXAt (index : Fin (width + 1)) : UnitaryOperator ctx.register :=
  (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (bank.position index)
    (bank.qubit index)).matrix environment

/-- Each actual initial X runs at the right endpoint of the original gap, in original order. -/
lemma Bank.initialX_eq_original_word (layout : bank.PrefixLayout) {N : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) (store : Store ctx)
    (values : bank.slotValues N store) :
    bank.initialXOperator environment store =
      (List.ofFn (fun gap => initialXAt bank environment (originalRight positive fits gap))).foldr
        (fun gate later => later * gate) 1 := by
  let invariant := bank.slotValues N
  let source (index : Fin (width + 1)) :=
    if initialXEnabled N index.val then initialXAt bank environment index else 1
  have each (index : Fin (width + 1)) (current : Store ctx) (valid : invariant current) :
      initialXSlotOperator bank index environment current = source index := by
    have outcomes := prefixSelector_values (model := BankModel width oracles) bank.scratch
      (bank.prefixFlags index) (readWord bank.order) (readWord bank.zero)
      (bank.suffix index) (readWord bank.oneBit) index false current N valid.orderValue
      valid.zeroValue (valid.suffixValue index) valid.oneBitValue layout.operands.orderFree
      layout.operands.zeroFree (layout.operands.suffixFree index) layout.operands.oneBitFree
      layout.operands.firstLowFree layout.operands.firstUpperFree (layout.flagLocal index)
    unfold initialXSlotOperator bankPrefixRecord source initialXEnabled
    dsimp only at outcomes
    change (if (Store.read _ (readBit (bank.prefixFlags index).x)).toBool then _ else _) = _
    rw [outcomes.1]
    rfl
  have fold := rangeOperator_eq_static (width + 1) bank.initialXSlot
    (initialXSlotRecord (oracles := oracles) bank)
    (fun index => initialXSlotOperator bank index environment) source invariant
    (initialXSlot_slotValues bank layout) each store values
  unfold Bank.initialXOperator
  rw [fold]
  have listPhase : List.ofFn source = (List.ofFn (id : Fin (width + 1) → _)).map source := by
    rw [List.map_ofFn]
    rfl
  rw [listPhase]
  change ((List.ofFn (id : Fin (width + 1) → _)).map
    (fun index => if initialXEnabled N index.val then initialXAt bank environment index else 1)
    ).foldr (fun gate later => later * gate) 1 = _
  rw [strip_idle_X, initialX_filter_eq_original positive fits, List.map_ofFn]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
