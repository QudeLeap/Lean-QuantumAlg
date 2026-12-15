/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.ModularAddition.RuntimeModulus.Controlled
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Retain
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Swap
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Compose
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Append

/-!
# Actual recursive saved-word frames for arbitrary-modulus multiplication

A frame level supplies one real padded word, one quantum multiplier bit and
one arbitrary dirty-control work bit. Complete physical placements only
identify these existing systems; every executed swap remains a paid list.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding

abbrev NativeRegisters (n : Nat) := QuantumAlg.MAU.ModularAddition.RuntimeModulus.Registers n

@[implicit_reducible]
def nativeEncoding (n : Nat) : BinaryLabelEncoding (NativeRegisters n) :=
  QuantumAlg.MAU.ModularAddition.RuntimeModulus.encoding n

abbrev Word (n : Nat) := Fin (2 ^ n)
abbrev Suffix (n : Nat) := Word n × (Bool × Bool)

@[implicit_reducible]
def suffixEncoding (n : Nat) : BinaryLabelEncoding (Suffix n) :=
  .prod (finIdentity n) ExternalWord.flags

def Registers (n : Nat) : Nat → Type
  | 0 => NativeRegisters n
  | count + 1 => Registers n count × Suffix n

@[implicit_reducible]
def encoding (n : Nat) : (count : Nat) → BinaryLabelEncoding (Registers n count)
  | 0 => nativeEncoding n
  | count + 1 => .prod (encoding n count) (suffixEncoding n)

def root (n : Nat) : (count : Nat) → Registers n count → NativeRegisters n
  | 0, state => state
  | count + 1, state => root n count state.1

def modifyRoot (n : Nat) : (count : Nat) → (NativeRegisters n → NativeRegisters n) →
    Registers n count → Registers n count
  | 0, action, state => action state
  | count + 1, action, state => (modifyRoot n count action state.1, state.2)

def rootGates (n : Nat) : (count : Nat) → List (GateSpec (nativeEncoding n)) →
    List (GateSpec (encoding n count))
  | 0, gates => gates
  | count + 1, gates => (rootGates n count gates).map (GateSpec.prodLeft (suffixEncoding n))

lemma rootGates_step (n count : Nat) (gates : List (GateSpec (nativeEncoding n)))
    (state : Registers n count) :
    stepList (rootGates n count gates) state = modifyRoot n count (stepList gates) state := by
  induction count with
  | zero => rfl
  | succ count ih =>
      erw [rootGates, stepList_prodLeft, ih]
      rfl

lemma rootGates_events (n count : Nat) (gates : List (GateSpec (nativeEncoding n))) :
    (rootGates n count gates).map (GateSpec.event .empty) =
      gates.map (GateSpec.event .empty) := by
  induction count with
  | zero => rfl
  | succ count ih => erw [rootGates, map_event_prodLeft, ih]

/-- The fixed level lift exposes its actual recursive target encoding to type-class search. -/
def liftGates (n count : Nat) (gates : List (GateSpec (encoding n count))) :
    List (GateSpec (encoding n (count + 1))) :=
  gates.map (GateSpec.prodLeft (suffixEncoding n))

lemma liftGates_step (n count : Nat) (gates : List (GateSpec (encoding n count)))
    (state : Registers n (count + 1)) :
    stepList (liftGates n count gates) state = (stepList gates state.1, state.2) := by
  unfold liftGates
  erw [stepList_prodLeft]

lemma liftGates_events (n count : Nat) (gates : List (GateSpec (encoding n count))) :
    (liftGates n count gates).map (GateSpec.event .empty) = gates.map (GateSpec.event .empty) := by
  unfold liftGates
  erw [map_event_prodLeft]

private def identityPlacement {Data : Type} (source : BinaryLabelEncoding Data) :
    FullPlacement source source :=
  FullPlacement.ofGrouping source source (Equiv.refl _) (Equiv.refl _) (by intros; rfl)

private def associate {A B C : Type} (a : BinaryLabelEncoding A)
    (b : BinaryLabelEncoding B) (c : BinaryLabelEncoding C) :
    FullPlacement (.prod a (.prod b c)) (.prod (.prod a b) c) :=
  (identityPlacement (.prod a b)).retainRight c

private def onRight {A B C : Type} (a : BinaryLabelEncoding A)
    {b : BinaryLabelEncoding B} {c : BinaryLabelEncoding C} (whole : FullPlacement b c) :
    FullPlacement (.prod a b) (.prod a c) :=
  ((FullPlacement.prodSwap a b).compose (whole.appendRight a)).compose
    (FullPlacement.prodSwap c a)

/-- Static four-block regrouping maps every original wire exactly once. -/
def interchange {A B C D : Type} (a : BinaryLabelEncoding A) (b : BinaryLabelEncoding B)
    (c : BinaryLabelEncoding C) (d : BinaryLabelEncoding D) :
    FullPlacement (.prod (.prod a c) (.prod b d)) (.prod (.prod a b) (.prod c d)) :=
  let middle := ((associate c b d).compose
    ((FullPlacement.prodSwap c b).appendRight d)).compose (associate b c d).inverse
  (((associate a c (.prod b d)).inverse.compose (onRight a middle)).compose
    (associate a b (.prod c d)))

lemma interchange_grouping {A B C D : Type} (a : BinaryLabelEncoding A)
    (b : BinaryLabelEncoding B) (c : BinaryLabelEncoding C) (d : BinaryLabelEncoding D)
    (state : (A × B) × (C × D)) :
    (interchange a b c d).grouping state =
      ((state.1.1, state.2.1), (state.1.2, state.2.2)) := rfl

/-- Complete complement of the actual native target word. -/
def TargetSaved (n : Nat) : Nat → Type
  | 0 => (((Word n × Bool) × Word n) × Bool)
  | count + 1 => TargetSaved n count × Suffix n

@[implicit_reducible]
def targetSavedEncoding (n : Nat) : (count : Nat) → BinaryLabelEncoding (TargetSaved n count)
  | 0 => .prod (.prod (.prod (finIdentity n) .bool) (finIdentity n)) .bool
  | count + 1 => .prod (targetSavedEncoding n count) (suffixEncoding n)

def targetPlacement (n : Nat) : (count : Nat) →
    FullPlacement (.prod (finIdentity n) (targetSavedEncoding n count)) (encoding n count)
  | 0 =>
      ((((FullPlacement.prodSwap (finIdentity n) (finIdentity n)).retainRight .bool).retainRight
        (finIdentity n)).compose
          (FullPlacement.prodSwap
            (QuantumAlg.MAU.Addition.TTK.overflowEncoding n) (finIdentity n))).retainRight .bool
  | count + 1 => (targetPlacement n count).retainRight (suffixEncoding n)

def replaceTarget (n count : Nat) (state : Registers n count) (value : Word n) :
    Registers n count :=
  modifyRoot n count (fun data => ((data.1.1, ((data.1.2.1.1, value), data.1.2.2)), data.2))
    state

lemma targetPlacement_read (n count : Nat) (state : Registers n count) :
    ((targetPlacement n count).grouping state).1 = (root n count state).1.2.1.2 := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih state.1

lemma targetPlacement_replace (n count : Nat) (state : Registers n count) (value : Word n) :
    (targetPlacement n count).grouping.symm
      (value, ((targetPlacement n count).grouping state).2) =
      replaceTarget n count state value := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change ((targetPlacement n count).grouping.symm
        (value, ((targetPlacement n count).grouping state.1).2), state.2) = _
      rw [ih]
      rfl

/-- The target and the new actual history word are a fully mapped pair of original blocks. -/
def historyPlacement (n count : Nat) :
    FullPlacement
      (.prod (.prod (finIdentity n) (finIdentity n))
        (.prod (targetSavedEncoding n count) ExternalWord.flags))
      (encoding n (count + 1)) :=
  (interchange (finIdentity n) (targetSavedEncoding n count) (finIdentity n)
    ExternalWord.flags).compose ((targetPlacement n count).appendRight (suffixEncoding n))

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
