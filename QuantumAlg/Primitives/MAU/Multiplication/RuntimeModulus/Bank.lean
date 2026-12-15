/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Product

/-!
# The actual zero history bank before the original complete quantum input

Static complete coordinates gather the existing history words into one
physical prefix. The modulus, operands, original multiplier bits and dirty
work remain in the original suffix. Placing each literal source primitive
introduces no executed permutation or hidden gate.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding

/-- Exactly one padded history word per declared scan position. -/
def History (n : Nat) : Nat → Type
  | 0 => Fin 1
  | count + 1 => History n count × Word n

def historyEncoding (n : Nat) : (count : Nat) → BinaryLabelEncoding (History n count)
  | 0 => finIdentity 0
  | count + 1 => .prod (historyEncoding n count) (finIdentity n)

/-- These are original supplied systems, including each quantum control and dirty work bit. -/
def Inputs (n : Nat) : Nat → Type
  | 0 => NativeRegisters n
  | count + 1 => Inputs n count × (Bool × Bool)

def inputEncoding (n : Nat) : (count : Nat) → BinaryLabelEncoding (Inputs n count)
  | 0 => nativeEncoding n
  | count + 1 => .prod (inputEncoding n count) ExternalWord.flags

def zeroHistory (n : Nat) : (count : Nat) → History n count
  | 0 => (0 : Fin 1)
  | count + 1 => (zeroHistory n count, zeroWord n)

def inputSeed (n : Nat) : (count : Nat) → NativeRegisters n → Saved count → Inputs n count
  | 0, state, _ => state
  | count + 1, state, saved => (inputSeed n count state saved.1, saved.2)

private def emptyPrefix {Data : Type} (source : BinaryLabelEncoding Data) :
    FullPlacement source (.prod (finIdentity 0) source) :=
  FullPlacement.ofGrouping source (.prod (finIdentity 0) source)
    { toFun := Prod.snd
      invFun := fun state => (0, state)
      left_inv := by
        intro state
        apply Prod.ext
        · apply Fin.ext
          have bound : state.1.val < 1 := by simpa only [pow_zero] using state.1.isLt
          change 0 = state.1.val
          omega
        · rfl
      right_inv := by intro state; rfl }
    (finCongr (Nat.zero_add source.width).symm) (by
      intro state index
      change (BinaryBasis.bigEndianEquiv (0 + source.width)).symm
        (prodEquiv (state.1, source.encode state.2))
        ((finCongr (Nat.zero_add source.width).symm) index) = _
      have position : (finCongr (Nat.zero_add source.width).symm) index =
          Fin.natAdd 0 index := by
        apply Fin.ext
        change index.val = 0 + index.val
        omega
      rw [position, BinaryBasis.bigEndianEquiv_prod_right]
      rfl)

/-- The complete grouping binds actual history-prefix and original input-suffix positions. -/
def placement (n : Nat) : (count : Nat) →
    FullPlacement (RuntimeModulus.encoding n count)
      (.prod (historyEncoding n count) (inputEncoding n count))
  | 0 => emptyPrefix (nativeEncoding n)
  | count + 1 => ((placement n count).appendRight (suffixEncoding n)).compose
      (interchange (historyEncoding n count) (finIdentity n)
        (inputEncoding n count) ExternalWord.flags)

lemma placement_seed (n count : Nat) (p a b : Word n) (borrowed : Bool) (saved : Saved count) :
    (placement n count).grouping
      (zeroHistory n count, inputSeed n count ((p, ((a, b), false)), borrowed) saved) =
        seed n count p a b borrowed saved := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change ((placement n count).grouping
        (zeroHistory n count, inputSeed n count _ saved.1), (zeroWord n, saved.2)) = _
      rw [ih]
      rfl

lemma history_width (n count : Nat) : (historyEncoding n count).width = count * n := by
  induction count with
  | zero =>
      change 0 = 0 * n
      rw [Nat.zero_mul]
  | succ count ih =>
      change (historyEncoding n count).width + n = _
      rw [ih]
      simp only [Nat.succ_mul]

lemma input_width (n count : Nat) : (inputEncoding n count).width = 3 * n + 2 + count * 2 := by
  induction count with
  | zero => exact QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_width n
  | succ count ih =>
      change (inputEncoding n count).width + (1 + 1) = _
      rw [ih]
      simp only [Nat.succ_mul, Nat.zero_mul]
      omega

lemma zeroHistory_encoding (n count : Nat) :
    ((historyEncoding n count).encode (zeroHistory n count)).val = 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change 0 + 2 ^ n * ((historyEncoding n count).encode (zeroHistory n count)).val = 0
      rw [ih, Nat.mul_zero, Nat.add_zero]

/-- Every original elementary gate is placed at the proved actual prefix/input positions. -/
def gates (n count : Nat) :
    List (GateSpec (.prod (historyEncoding n count) (inputEncoding n count))) :=
  (RuntimeModulus.gates n count).map (placement n count).placeGate

lemma events (n count : Nat) :
    (gates n count).map (GateSpec.event .empty) =
      (RuntimeModulus.gates n count).map (GateSpec.event .empty) := by
  simp only [gates, List.map_map, Function.comp_def, FullPlacement.placeGate_event]

/-- A changed result remains in the original input; every freshly prepared history word is zero. -/
lemma canonical_product (n count : Nat) (p a b : Word n) (borrowed : Bool) (saved : Saved count)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (gates n count)
        (zeroHistory n count, inputSeed n count ((p, ((a, b), false)), borrowed) saved) =
      (zeroHistory n count, inputSeed n count
        ((p, ((a, productWord p a b (by omega) (savedValue count saved)), false)),
          borrowed) saved) := by
  erw [gates, FullPlacement.placeGates_step]
  unfold FullPlacement.step
  rw [placement_seed]
  change (placement n count).grouping.symm (RuntimeModulus.step n count _) = _
  rw [RuntimeModulus.canonical_product n count p a b borrowed saved ha hb padded]
  apply (placement n count).grouping.injective
  rw [Equiv.apply_symm_apply, placement_seed]

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank
