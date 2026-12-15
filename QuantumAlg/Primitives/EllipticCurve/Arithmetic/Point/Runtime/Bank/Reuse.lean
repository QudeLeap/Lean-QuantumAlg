/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Restoration
import all QuantumAlg.Components.Encoded.BitGates.StateEquality

/-! # Two real forward native products restore and reuse the same complete runtime workspace -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus

/-- The second forward product consumes the actual canonical target from the first product. -/
lemma native_twice_canonical {w capacity : Nat} (within : w ≤ capacity)
    (ports : RuntimeCoordinates.Ports) (state : RuntimeWorkspace.Data w × Frame.Raw capacity)
    (p a b : Word (w + 1)) (dirty : Bool) (saved : Saved w)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ (w + 1))
    (input : ((RuntimeNative.placement within ports).grouping state).1 =
      (Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w ((p, ((a, b), false)), dirty) saved)) :
    (RuntimeNative.placement within ports).grouping
      (stepList (RuntimeNative.gates within ports)
        (stepList (RuntimeNative.gates within ports) state)) =
      ((Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w
          ((p, ((a, productWord p a (productWord p a b (by omega) (savedValue w saved))
            (by omega) (savedValue w saved)), false)), dirty) saved),
        ((RuntimeNative.placement within ports).grouping state).2) := by
  let middle := stepList (RuntimeNative.gates within ports) state
  let firstTarget := productWord p a b (by omega) (savedValue w saved)
  have first := RuntimeNative.canonical_product within ports state p a b dirty saved
    ha hb padded input
  have secondInput := congrArg Prod.fst first
  have canonical : firstTarget.val < p.val := Nat.mod_lt _ (by omega)
  have second := RuntimeNative.canonical_product within ports middle p a firstTarget dirty saved
    ha canonical padded secondInput
  have retained := congrArg Prod.snd first
  rw [retained] at second
  exact second

/-- Both actual forward calls return every workspace field, including both fresh padding bits. -/
lemma twoGates_workspace (w : Nat) (ports : RuntimeCoordinates.Ports) (state : Prefix w)
    (p a b : Word (w + 1)) (dirty : Bool) (saved : Saved w)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ (w + 1))
    (input : ((RuntimeNative.placement (Nat.le_succ w) ports).grouping
      (state.1, state.2.1)).1 =
      (Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w ((p, ((a, b), false)), dirty) saved)) :
    (stepList (twoGates w ports) state).1 = state.1 := by
  let original := (state.1, state.2.1)
  let middle := stepList (RuntimeNative.gates (Nat.le_succ w) ports) original
  let firstTarget := productWord p a b (by omega) (savedValue w saved)
  have first := RuntimeNative.canonical_product (Nat.le_succ w) ports original p a b dirty
    saved ha hb padded input
  have firstRestore := native_workspace_restored (Nat.le_succ w) ports original p a b dirty
    saved ha hb padded input
  have secondInput := congrArg Prod.fst first
  have canonical : firstTarget.val < p.val := Nat.mod_lt _ (by omega)
  have secondRestore := native_workspace_restored (Nat.le_succ w) ports middle p a firstTarget
    dirty saved ha canonical padded secondInput
  rw [twoGates, GateSpec.stepList_append, callGates_step, callGates_step]
  exact secondRestore.trans firstRestore

/-- The loader's actual target flips keep the complete old window and all other workspace fields. -/
lemma load_retained (w : Nat) (p : Word (w + 1)) (state : Prefix w) :
    let out := stepList (StoredWordInput.loadGateList (modulusWord w) p
      (List.finRange (w + 1))) state
    (out.1.2, out.2) = (state.1.2, state.2) := by
  dsimp only
  rw [StoredWordInput.full_loadGateList]
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
    (project := fun value : Prefix w => (value.1.2, value.2))
  intro gate present
  rw [EncodedBit.Word.xorConstantGates] at present
  obtain ⟨index, _member, rfl⟩ := List.mem_map.mp present
  intro value
  rfl

private lemma load_word (w : Nat) (p before after : Word (w + 1)) (state : Prefix w)
    (initial : state.1.1 = before)
    (bits : ∀ index : Fin (w + 1),
      (before.val.testBit index.val ^^ p.val.testBit index.val) = after.val.testBit index.val) :
    (stepList (StoredWordInput.loadGateList (modulusWord w) p
      (List.finRange (w + 1))) state).1.1 = after := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := StoredWordInput.full_load_get (modulusWord w) p index
    (modulusWord_distinct w) state
  change (modulusBit w index).get _ =
    ((modulusBit w index).get state ^^ p.val.testBit index.val) at actual
  rw [modulusBit_get, modulusBit_get, initial] at actual
  exact actual.trans (bits index)

/-- Actual loading changes the freshly prepared zero modulus to the original source word. -/
lemma load_zero (w : Nat) (p : Word (w + 1))
    (rest : RuntimeWorkspace.Flags × (Word w × Bank.History (w + 1) w))
    (original : Window.Raw (w + 1)) :
    stepList (StoredWordInput.loadGateList (modulusWord w) p (List.finRange (w + 1)))
      ((0, rest), original) = ((p, rest), original) := by
  let out := stepList (StoredWordInput.loadGateList (modulusWord w) p
    (List.finRange (w + 1))) ((0, rest), original)
  have word : out.1.1 = p := load_word w p 0 p _ rfl
    (fun _ => by rw [Fin.val_zero, Nat.zero_testBit, Bool.false_xor])
  have retained := load_retained w p ((0, rest), original)
  change (out.1.2, out.2) = (rest, original) at retained
  simp only [Prod.mk.injEq] at retained
  exact Prod.ext (Prod.ext word retained.1) retained.2

/-- The second real loader uncomputes the original modulus and retains the entire other frame. -/
lemma unload_self (w : Nat) (p : Word (w + 1))
    (rest : RuntimeWorkspace.Flags × (Word w × Bank.History (w + 1) w))
    (original : Window.Raw (w + 1)) :
    stepList (StoredWordInput.loadGateList (modulusWord w) p (List.finRange (w + 1)))
      ((p, rest), original) = ((0, rest), original) := by
  let out := stepList (StoredWordInput.loadGateList (modulusWord w) p
    (List.finRange (w + 1))) ((p, rest), original)
  have word : out.1.1 = 0 := load_word w p p 0 _ rfl
    (fun _ => by rw [Bool.xor_self, Fin.val_zero, Nat.zero_testBit])
  have retained := load_retained w p ((p, rest), original)
  change (out.1.2, out.2) = (rest, original) at retained
  simp only [Prod.mk.injEq] at retained
  exact Prod.ext (Prod.ext word retained.1) retained.2

/-- Proof-only resolved arms of the one fixed load, two fixed native calls and fixed unload. -/
def resolvedGates (w : Nat) (ports : RuntimeCoordinates.Ports) (p : Word (w + 1)) :=
  StoredWordInput.loadGateList (modulusWord w) p (List.finRange (w + 1)) ++
    (twoGates w ports ++
      StoredWordInput.loadGateList (modulusWord w) p (List.finRange (w + 1)))

/-- The actual two-product pipeline returns the entire paid quantum workspace to zero. -/
lemma resolved_workspace_zero (w : Nat) (ports : RuntimeCoordinates.Ports)
    (original : Window.Raw (w + 1)) (p a b : Word (w + 1)) (dirty : Bool) (saved : Saved w)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ (w + 1))
    (input : ((RuntimeNative.placement (Nat.le_succ w) ports).grouping
      (RuntimeWorkspace.withModulus w p, original.1)).1 =
      (Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w ((p, ((a, b), false)), dirty) saved)) :
    (stepList (resolvedGates w ports p) (RuntimeWorkspace.zero w, original)).1 =
      RuntimeWorkspace.zero w := by
  rw [resolvedGates, GateSpec.stepList_append, GateSpec.stepList_append]
  have loaded := load_zero w p (RuntimeWorkspace.zero w).2 original
  change stepList _ (RuntimeWorkspace.zero w, original) =
    (RuntimeWorkspace.withModulus w p, original) at loaded
  rw [loaded]
  let middle := stepList (twoGates w ports) (RuntimeWorkspace.withModulus w p, original)
  have restored := twoGates_workspace w ports (RuntimeWorkspace.withModulus w p, original)
    p a b dirty saved ha hb padded input
  change middle.1 = RuntimeWorkspace.withModulus w p at restored
  have shape : middle = (RuntimeWorkspace.withModulus w p, middle.2) :=
    Prod.ext restored rfl
  change (stepList _ middle).1 = _
  rw [shape]
  exact congrArg Prod.fst (unload_self w p (RuntimeWorkspace.zero w).2 middle.2)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
