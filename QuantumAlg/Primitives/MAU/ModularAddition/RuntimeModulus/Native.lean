/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.TTK.Comparison
import all QuantumAlg.Components.Encoded.BitGates.Controlled.ExternalWord
import all QuantumAlg.Components.Encoded.BitGates.Word.Swap
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-!
# Padded quantum-register modulus addition

Three actual equal-width words hold modulus, addend and target. The two
suffix bits hold reduction work and arbitrary borrowed lowering work. The
fixed gate list is independent of every word value. Its action is exact on
all basis labels, and canonical residues restore the reduction bit. Choosing
`n = w + 1` admits every positive modulus at most `2^w`, including one and
even moduli, without overflowing the padded addition.
[TTK09, qic-loglogaddition-quant.tex:285-318; HRS16, paper.tex:217-225].
-/

namespace QuantumAlg.MAU.ModularAddition.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Addition QuantumAlg.MAU.Addition.TTK

abbrev Registers (n : Nat) := (Fin (2 ^ n) × OverflowRegisters n) × Bool
@[implicit_reducible] def innerEncoding (n : Nat) :=
  BinaryLabelEncoding.prod (finIdentity n) (overflowEncoding n)
@[implicit_reducible] def encoding (n : Nat) : BinaryLabelEncoding (Registers n) :=
  .prod (innerEncoding n) .bool

lemma body_width (n : Nat) : (encoding n).width = 3 * n + 2 := by
  change (n + (n + n + 1)) + 1 = 3 * n + 2
  omega

lemma controlled_width (n : Nat) : (ExternalWord.encoding (encoding n)).width = 3 * n + 4 := by
  change (encoding n).width + (1 + 1) = 3 * n + 4
  rw [body_width]

def pbit (n : Nat) (i : Fin n) : EncodedBit (encoding n) :=
  prodLeftBit (innerEncoding n) .bool
    (prodLeftBit (finIdentity n) (overflowEncoding n)
      (finIdentityBit n (WireAddress.littleEndianWire i)))
def abit (n : Nat) (i : Fin n) : EncodedBit (encoding n) :=
  prodLeftBit (innerEncoding n) .bool
    (prodRightBit (finIdentity n) (overflowEncoding n) (withOverflowBit (leftBit n i)))
def flag (n : Nat) : EncodedBit (encoding n) :=
  prodLeftBit (innerEncoding n) .bool
    (prodRightBit (finIdentity n) (overflowEncoding n) (overflowBit n))
def dirty (n : Nat) : EncodedBit (encoding n) :=
  prodRightBit (innerEncoding n) .bool boolBit

def liftOverflow (n : Nat) (gates : List (GateSpec (overflowEncoding n))) :
    List (GateSpec (encoding n)) :=
  (gates.map (GateSpec.prodRight (finIdentity n))).map (GateSpec.prodLeft .bool)
def liftBase (n : Nat) (gates : List (GateSpec (TTK.encoding n))) :
    List (GateSpec (encoding n)) :=
  liftOverflow n (gates.map (GateSpec.prodLeft .bool))

lemma p_a_separate (n : Nat) (i : Fin n) : (pbit n i).wire ≠ (abit n i).wire := by
  intro same
  have values := congrArg Fin.val same
  change n - 1 - i.val = n + (n - 1 - i.val) at values
  have bound := i.isLt
  omega

def swapPA (n : Nat) : List (GateSpec (encoding n)) :=
  EncodedBit.Word.swapGates ⟨pbit n⟩ ⟨abit n⟩ (p_a_separate n)


lemma swap_pbit_get (n : Nat) (i : Fin n) (state : Registers n) :
    (pbit n i).get state = state.1.1.val.testBit i.val := by
  change state.1.1.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire i)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

lemma swap_abit_get (n : Nat) (i : Fin n) (state : Registers n) :
    (abit n i).get state = state.1.2.1.1.val.testBit i.val := by
  exact ttkLeftBit_get n i state.1.2.1

lemma swapPA_step (n : Nat) (state : Registers n) :
    stepList (swapPA n) state =
      ((state.1.2.1.1, ((state.1.1, state.1.2.1.2), state.1.2.2)), state.2) := by
  have pd : ∀ i j : Fin n, i ≠ j → (pbit n i).wire ≠ (pbit n j).wire := by
    intro i j different equal
    have values := congrArg Fin.val equal
    change n - 1 - i.val = n - 1 - j.val at values
    have hi := i.isLt
    have hj := j.isLt
    apply different
    apply Fin.ext
    omega
  have ad : ∀ i j : Fin n, i ≠ j → (abit n i).wire ≠ (abit n j).wire := by
    intro i j different equal
    have values := congrArg Fin.val equal
    change n + (n - 1 - i.val) = n + (n - 1 - j.val) at values
    have hi := i.isLt
    have hj := j.isLt
    apply different
    apply Fin.ext
    omega
  have cross : ∀ i j : Fin n, (pbit n i).wire ≠ (abit n j).wire := by
    intro i j equal
    have values := congrArg Fin.val equal
    change n - 1 - i.val = n + (n - 1 - j.val) at values
    have hi := i.isLt
    have hj := j.isLt
    omega
  let swapped := stepList (swapPA n) state
  have pCorrect : swapped.1.1 = state.1.2.1.1 := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq (width := n)
    intro i
    have read := EncodedBit.Word.swapStep_get_left ⟨pbit n⟩ ⟨abit n⟩
      (p_a_separate n) i (fun j different => pd j i different)
      (fun j => (cross i j).symm) (fun j => cross j i)
      (fun j different => ad j i different) state
    change (pbit n i).get swapped = (abit n i).get state at read
    rw [swap_pbit_get, swap_abit_get] at read
    exact read
  have aCorrect : swapped.1.2.1.1 = state.1.1 := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq (width := n)
    intro i
    have read := EncodedBit.Word.swapStep_get_right ⟨pbit n⟩ ⟨abit n⟩
      (p_a_separate n) i (fun j different => pd j i different)
      (fun j => (cross i j).symm) (fun j => cross j i)
      (fun j different => ad j i different) state
    change (abit n i).get swapped = (pbit n i).get state at read
    rw [swap_abit_get, swap_pbit_get] at read
    exact read
  have retained := EncodedBit.Word.swapStep_preserves_projection ⟨pbit n⟩ ⟨abit n⟩
    (p_a_separate n) (fun s : Registers n => (s.1.2.1.2, s.1.2.2, s.2))
    (by intro i s; rfl) (by intro i s; rfl) state
  change (swapped.1.2.1.2, swapped.1.2.2, swapped.2) =
    (state.1.2.1.2, state.1.2.2, state.2) at retained
  exact Prod.ext (Prod.ext pCorrect (Prod.ext
    (Prod.ext aCorrect (congrArg Prod.fst retained))
    (congrArg (fun value => value.2.1) retained)))
    (congrArg (fun value => value.2.2) retained)

lemma control_disjoint (n : Nat) (body : List (GateSpec (TTK.encoding n)))
    (gate : GateSpec (encoding n)) (present : gate ∈ liftBase n body) :
    GateSpec.bitDisjoint (flag n) gate := by
  obtain ⟨middle, hm, rfl⟩ := List.mem_map.mp present
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hm
  obtain ⟨base, _, rfl⟩ := List.mem_map.mp ho
  exact bitDisjoint_prodLeft_of_bitDisjoint .bool _ _
    (bitDisjoint_prodRight_of_bitDisjoint (finIdentity n) _ _
      (bitDisjoint_prodLeft_rightBit (TTK.encoding n) .bool boolBit base))

lemma work_disjoint (n : Nat) (body : List (GateSpec (TTK.encoding n)))
    (gate : GateSpec (encoding n)) (present : gate ∈ liftBase n body) :
    GateSpec.bitDisjoint (dirty n) gate := by
  obtain ⟨middle, _, rfl⟩ := List.mem_map.mp present
  exact bitDisjoint_prodLeft_rightBit (innerEncoding n) .bool boolBit middle

lemma control_work (n : Nat) : (flag n).wire ≠ (dirty n).wire := by
  exact (prodRightBit_wire_ne_prodLeftBit_wire (innerEncoding n) .bool boolBit _).symm

def correctionGates (n : Nat) : List (GateSpec (encoding n)) :=
  listWithDirtyControl (flag n) (dirty n) (liftBase n (subtractionGates n))
    (control_disjoint n _) (work_disjoint n _) (control_work n)

lemma correction_step (n : Nat) (state : Registers n) :
    stepList (correctionGates n) state =
      ((state.1.1, if state.1.2.2 then
        (subtractionOutput state.1.2.1, state.1.2.2) else state.1.2), state.2) := by
  unfold correctionGates
  erw [listWithDirtyControl_step]
  change (if state.1.2.2 then stepList (liftBase n (subtractionGates n)) state else state) = _
  unfold liftBase liftOverflow
  erw [stepList_prodLeft, stepList_prodRight, stepList_prodLeft, ttkSubtraction_step]
  cases state.1.2.2 <;> rfl


def body (n : Nat) : List (GateSpec (encoding n)) :=
  liftBase n (lowRippleGates n) ++ swapPA n ++
  liftOverflow n (comparisonGates n) ++ [.x (flag n)] ++
  correctionGates n ++ swapPA n ++ liftOverflow n (comparisonGates n)

lemma liftOverflow_step (n : Nat) (gates : List (GateSpec (overflowEncoding n)))
    (state : Registers n) : stepList (liftOverflow n gates) state =
      ((state.1.1, stepList gates state.1.2), state.2) := by
  unfold liftOverflow
  erw [stepList_prodLeft, stepList_prodRight]

lemma liftBase_step (n : Nat) (gates : List (GateSpec (TTK.encoding n)))
    (state : Registers n) : stepList (liftBase n gates) state =
      ((state.1.1, (stepList gates state.1.2.1, state.1.2.2)), state.2) := by
  rw [liftBase, liftOverflow_step]
  erw [stepList_prodLeft]

def arithmeticBody (n : Nat) (state : Registers n) : Registers n :=
  let sum := lowOutput state.1.2.1
  let f := !(state.1.2.2 ^^ decide (sum.2.val < state.1.1.val))
  let reduced := if f then subtractionOutput (state.1.1, sum.2) else (state.1.1, sum.2)
  ((reduced.1, ((sum.1, reduced.2), f ^^ decide (reduced.2.val < sum.1.val))), state.2)

lemma flag_step (n : Nat) (state : Registers n) :
    stepList [.x (flag n)] state =
      ((state.1.1, (state.1.2.1, !state.1.2.2)), state.2) := rfl

lemma body_step (n : Nat) (state : Registers n) :
    stepList (body n) state = arithmeticBody n state := by
  simp only [body, stepList_append, liftBase_step, liftOverflow_step,
    ttkLowRipple_step, ttkComparison_step, swapPA_step, correction_step,
    flag_step, comparisonOutput, arithmeticBody]
  split_ifs <;> rfl

lemma body_canonical (n : Nat) (p a b : Fin (2 ^ n)) (dirtyValue : Bool)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    (stepList (body n) ((p, ((a, b), false)), dirtyValue)).1.2.1.2.val =
        (a.val + b.val) % p.val ∧
      (stepList (body n) ((p, ((a, b), false)), dirtyValue)).1.2.2 = false := by
  have bounded : a.val + b.val < 2 ^ n := by omega
  let sum : Fin (2 ^ n) := ⟨a.val + b.val, bounded⟩
  have added : lowOutput (a, b) = (a, sum) := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact Nat.mod_eq_of_lt bounded
  rw [body_step]
  simp only [arithmeticBody, added, Bool.false_xor]
  by_cases reduce : a.val + b.val < p.val
  · have selected : decide (sum.val < p.val) = true := decide_eq_true reduce
    simp only [selected, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.false_xor, sum]
    constructor
    · exact (Nat.mod_eq_of_lt reduce).symm
    · exact decide_eq_false (by omega)
  · have selected : decide (sum.val < p.val) = false := decide_eq_false reduce
    rw [selected]
    simp only [Bool.not_false, ↓reduceIte, Bool.true_xor]
    have subtraction := ttkSubtractionOutput_right_value n (p, sum)
    have wrapped : (subtractionOutput (p, sum)).2.val = a.val + b.val - p.val := by
      rw [subtraction]
      change (a.val + b.val + 2 ^ n - p.val) % 2 ^ n = _
      rw [show a.val + b.val + 2 ^ n - p.val = (a.val + b.val - p.val) + 2 ^ n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [wrapped]
    constructor
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · have smaller : a.val + b.val - p.val < a.val := by omega
      rw [decide_eq_true smaller]
      rfl


lemma body_retained (n : Nat) (state : Registers n) :
    (stepList (body n) state).1.1 = state.1.1 ∧
      (stepList (body n) state).1.2.1.1 = state.1.2.1.1 ∧
      (stepList (body n) state).2 = state.2 := by
  rw [body_step]
  simp only [arithmeticBody]
  split_ifs <;> simp [subtractionOutput, lowOutput]

/-- Compile exactly the fixed native list on its three-word physical frame. -/
def program (n : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding n).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (body n)

/-- Every canonical basis amplitude, including dirty work, has the exact native action. -/
lemma program_realizes (n : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding n) (program n) environment (arithmeticBody n) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (body n) (body_step n) environment

/-- The actual native inverse restores the complete label, not just the result word. -/
lemma reverse_restores (n : Nat) (state : Registers n) :
    stepList (body n).reverse (arithmeticBody n state) = state := by
  rw [← body_step]
  exact stepList_reverse_stepList (body n) state

/-- An operand of the original width embeds into the real one-bit padded word. -/
def paddedWord (w : Nat) (value : Fin (2 ^ w)) : Fin (2 ^ (w + 1)) :=
  ⟨value.val, by
    have positive := Nat.two_pow_pos w
    have bound := value.isLt
    rw [pow_succ]
    omega⟩

/-- The modulus field has a real extra bit, so the original capacity value is representable. -/
def paddedModulus (w : Nat) (value : Fin (2 ^ w + 1)) : Fin (2 ^ (w + 1)) :=
  ⟨value.val, by
    have positive := Nat.two_pow_pos w
    have bound := value.isLt
    rw [pow_succ]
    omega⟩

/-- Complete canonical output, with physical modulus/addend and borrowed-bit restoration. -/
lemma padded_canonical (w : Nat) (p : Fin (2 ^ w + 1)) (a b : Fin (2 ^ w))
    (borrowed : Bool) (ha : a.val < p.val) (hb : b.val < p.val) :
    let out := stepList (body (w + 1))
      ((paddedModulus w p, ((paddedWord w a, paddedWord w b), false)), borrowed)
    out.1.1 = paddedModulus w p ∧ out.1.2.1.1 = paddedWord w a ∧
      out.1.2.1.2.val = (a.val + b.val) % p.val ∧
        out.1.2.2 = false ∧ out.2 = borrowed := by
  have capacity : 2 * (paddedModulus w p).val ≤ 2 ^ (w + 1) := by
    change 2 * p.val ≤ 2 ^ (w + 1)
    have bound := p.isLt
    rw [pow_succ]
    omega
  have correct := body_canonical (w + 1) (paddedModulus w p)
    (paddedWord w a) (paddedWord w b) borrowed ha hb capacity
  have kept := body_retained (w + 1)
    ((paddedModulus w p, ((paddedWord w a, paddedWord w b), false)), borrowed)
  exact ⟨kept.1, kept.2.1, correct.1, correct.2, kept.2.2⟩

/-- Appending arbitrary spectators leaves their complete label untouched. -/
lemma spectators_step {Spectator : Type} (spectator : BinaryLabelEncoding Spectator)
    (n : Nat) (state : Registers n × Spectator) :
    stepList ((body n).map (GateSpec.prodLeft spectator)) state =
      (arithmeticBody n state.1, state.2) := by
  rw [stepList_prodLeft, body_step]

end

end QuantumAlg.MAU.ModularAddition.RuntimeModulus
