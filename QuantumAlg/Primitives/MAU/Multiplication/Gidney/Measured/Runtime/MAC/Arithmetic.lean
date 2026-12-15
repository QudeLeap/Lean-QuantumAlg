/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Arithmetic
import all QuantumAlg.Util.Nat.FixedWidth.Modular.Accumulate

/-!
# Runtime MAC label arithmetic and original frame preservation

Actual stored coefficient and extended modulus reads determine only the
mathematical interpretation. The fixed source-order scan adds the independent
binary-prefix product, including modulus one, even and full-capacity moduli.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC

noncomputable section

open Execution Execution.Instrument
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The mathematical prefix follows the same fixed chronological source positions as the code. -/
def prefixLabel (layout : Measured.Layout encoding width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (count : Nat) → count ≤ width → Data → Data
  | 0, _, state => state
  | count + 1, bounded, state =>
      Row.label (oracles := oracles) (services := services)
        layout ⟨count, by omega⟩ coefficient modulus store
        (prefixLabel layout coefficient modulus store count (by omega) state)

/-- Only original clean helpers, a clean flag and a canonical accumulator initialize the scan. -/
def Ready (layout : Measured.Layout encoding width) (modulus : Nat) (state : Data) : Prop :=
  (∀ helper, (layout.clean helper).get state = false) ∧
    layout.flag.get state = false ∧ (layout.targetWord state).toNat < modulus

/-- Every actual row weight contributes its original measurement scalar, in chronological order. -/
def prefixScalar (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (count : Nat) → count ≤ width → ℂ
  | 0, _ => 1
  | count + 1, bounded =>
      prefixScalar coefficient modulus store count (by omega) *
        Capacity.capacityScalar (store.read modulus).toNat
          (Row.weightValue (oracles := oracles) (services := services)
            ⟨count, by omega⟩ coefficient modulus store)

/-- The actual label scan preserves the full frame and satisfies the independent bit-prefix sum. -/
lemma mac_prefix_label (layout : Measured.Layout encoding width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (state : Data)
    (ready : Ready layout (store.read modulus).toNat state) (count : Nat)
    (bounded : count ≤ width) :
    let current := prefixLabel (oracles := oracles) (services := services)
      layout coefficient modulus store count bounded state
    layout.FrameInvariant state current ∧ Ready layout (store.read modulus).toNat current ∧
      (layout.targetWord current).toNat = if layout.control.get state then
        Nat.FixedWidth.ModularAccumulate.accumulateSelected (store.read modulus).toNat
          (store.read coefficient).toNat (layout.sourceWord state).toNat
          (layout.targetWord state).toNat count else (layout.targetWord state).toNat := by
  induction count with
  | zero =>
      dsimp only [prefixLabel]
      refine ⟨layout.multiplication_frame_initial state ready.1, ready, ?_⟩
      simp only [Nat.FixedWidth.ModularAccumulate.accumulateSelected_zero,
        Nat.mod_eq_of_lt ready.2.2, ite_self]
  | succ count ih =>
      obtain ⟨earlier, retained, value⟩ := ih (by omega)
      let current := prefixLabel (oracles := oracles) (services := services)
        layout coefficient modulus store count (by omega) state
      have framed := Row.row_label_frame (oracles := oracles) (services := services)
        layout ⟨count, by omega⟩ coefficient modulus store current retained.1 retained.2.1
      have flagged := Row.row_label_flag (oracles := oracles) (services := services)
        layout ⟨count, by omega⟩ coefficient modulus store positive fitted current
        retained.2.2 retained.1 retained.2.1
      have output := Row.row_label_output (oracles := oracles) (services := services)
        layout ⟨count, by omega⟩ coefficient modulus store positive fitted current
        retained.2.2 retained.1 retained.2.1
      dsimp only [prefixLabel]
      refine ⟨Measured.Layout.multiplication_frame_trans earlier framed,
        ⟨framed.clean, flagged, ?_⟩, ?_⟩
      · rw [output]
        split
        · exact Nat.mod_lt _ positive
        · exact retained.2.2
      · rw [output, earlier.control,
          ← layout.multiplicationSourceWord_bit current count (by omega), earlier.source, value]
        rw [Nat.FixedWidth.ModularAccumulate.accumulateSelected_succ,
          Nat.FixedWidth.ModularAccumulate.selectedBitContribution_eq_if,
          Nat.FixedWidth.ModularAccumulate.stageConstantResidue]
        cases layout.control.get state <;>
          cases (layout.sourceWord state).toNat.testBit count <;>
          simp [Nat.mod_eq_of_lt
            (Nat.FixedWidth.ModularAccumulate.accumulateSelected_lt positive)]

/-- The full actual label scan adds the stored coefficient times the original entire source word. -/
lemma mac_prefix_full_value (layout : Measured.Layout encoding width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (state : Data)
    (ready : Ready layout (store.read modulus).toNat state) :
    (layout.targetWord (prefixLabel (oracles := oracles) (services := services)
      layout coefficient modulus store width le_rfl state)).toNat =
      if layout.control.get state then
        ((layout.targetWord state).toNat + (store.read coefficient).toNat *
          (layout.sourceWord state).toNat) % (store.read modulus).toNat
      else (layout.targetWord state).toNat := by
  have result := (mac_prefix_label (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready width le_rfl).2.2
  rw [Nat.FixedWidth.ModularAccumulate.accumulateSelected_eq_add_mul_mod_of_lt_two_pow
    (layout.sourceWord state).isLt] at result
  exact result

/-- The full coherent prefix interpretation uses the original state and actual stored operands. -/
def Action (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (count : Nat) (bounded : count ≤ width) (operator : HilbertOperator ctx.register) : Prop :=
  ∀ (Reference : Register) (Index : Type) [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
    (∀ index, Ready layout (store.read modulus).toNat (state index)) →
    (referenceLift Reference operator).applyVec
      (Scope.coherentVector physical sameWires state reference amplitude) =
        Scope.coherentVector physical sameWires
          (fun index => prefixLabel (oracles := oracles) (services := services)
            layout coefficient modulus store count bounded (state index)) reference
          (fun index => amplitude index * prefixScalar (oracles := oracles) (services := services)
            coefficient modulus store count bounded)

/-- Each nonzero actual prefix has the complete same-record coherent multiply-accumulate action. -/
lemma mac_prefix_actual_action (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (count : Nat)
    (bounded : count ≤ width) :
    let chosen := prefixActual layout physical sameWires coefficient modulus environment
      count bounded
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      Action (oracles := oracles) (services := services) layout physical sameWires
        coefficient modulus store count bounded (chosen.2.2.operator (store, hidden) outcome) := by
  induction count with
  | zero =>
      dsimp only
      intro hidden outcome
      right
      intro Reference Index _ state reference amplitude _ready
      change (referenceLift Reference (1 : HilbertOperator ctx.register)).applyVec _ = _
      simp only [Scope.lift_one, HilbertOperator.one_applyVec, prefixLabel, prefixScalar, mul_one]
  | succ count ih =>
      dsimp only
      intro hidden outcome
      let first := prefixActual layout physical sameWires coefficient modulus environment
        count (by omega)
      let last := Row.actual layout ⟨count, by omega⟩ physical sameWires coefficient modulus
        environment
      let : Fintype first.1 := first.2.1
      let : Fintype last.1 := last.2.1
      have restored := mac_prefix_actual_state layout physical sameWires coefficient modulus
        environment count (by omega) (store, hidden) outcome.1
      change last.2.2.operator (first.2.2.record (store, hidden) outcome.1).1 outcome.2 *
          first.2.2.operator (store, hidden) outcome.1 = 0 ∨
        Action (oracles := oracles) (services := services) layout physical sameWires
          coefficient modulus store (count + 1) bounded
          (last.2.2.operator (first.2.2.record (store, hidden) outcome.1).1 outcome.2 *
            first.2.2.operator (store, hidden) outcome.1)
      rw [restored]
      rcases ih (by omega) hidden outcome.1 with zero | firstAction
      · exact Or.inl (by rw [zero, mul_zero])
      rcases Row.row_actual_action layout ⟨count, by omega⟩ physical sameWires coefficient modulus
        environment store fitted hidden outcome.2 with zero | lastAction
      · exact Or.inl (by rw [zero, zero_mul])
      right
      intro Reference Index _ state reference amplitude ready
      rw [referenceLift_mul, HilbertOperator.mul_applyVec, firstAction _ _ _ _ _ ready]
      have clean : ∀ index, Capacity.capacityClean (Row.frame layout ⟨count, by omega⟩)
          (prefixLabel (oracles := oracles) (services := services)
            layout coefficient modulus store count (by omega) (state index)) := by
        intro index
        have retained := (mac_prefix_label (oracles := oracles) (services := services)
          layout coefficient modulus store positive fitted (state index) (ready index)
            count (by omega)).2.1.1
        cases width with
        | zero => omega
        | succ width => exact retained
      have result := lastAction Reference Index
        (fun index => prefixLabel (oracles := oracles) (services := services)
          layout coefficient modulus store count (by omega) (state index)) reference
        (fun index => amplitude index * prefixScalar (oracles := oracles) (services := services)
          coefficient modulus store count (by omega)) clean
      simpa only [prefixLabel, prefixScalar, Row.label, mul_assoc] using result

/-- The full-width action includes the genuine width-zero identity without an unused frame. -/
def FullAction (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    {width : Nat} → (layout : Frame encoding width) →
      CInputRef ctx (.unsignedWord width) → CInputRef ctx (.unsignedWord (width + 1)) →
        Store ctx → HilbertOperator ctx.register → Prop
  | 0, _, _, _, _, operator => operator = 1
  | width + 1, layout, coefficient, modulus, store, operator =>
      Action (oracles := oracles) (services := services) layout physical sameWires
        coefficient modulus store (width + 1) le_rfl operator

/-- Every nonzero record of the actual full program has its original complete coherent MAC
action. -/
lemma mac_actual_action (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      FullAction (oracles := oracles) (services := services) physical sameWires layout
        coefficient modulus store (chosen.2.2.operator (store, hidden) outcome) := by
  cases width with
  | zero => intros; exact Or.inr rfl
  | succ width =>
      exact mac_prefix_actual_action layout physical sameWires coefficient modulus environment
        store positive fitted _ le_rfl

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC
