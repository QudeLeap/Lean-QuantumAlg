/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# Full actual workspace restoration under a canonical forward native product

All selected workspace positions are checked, including the fresh target pad.
The latter is zero because both canonical targets are below 2^w. Original
point high bits are different systems in the retained full complement.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus

private lemma pair_left {A B : Type} (a : BinaryLabelEncoding A) (b : BinaryLabelEncoding B)
    (first : A) (second : B) (index : Fin a.width) :
    (BinaryBasis.bigEndianEquiv (a.width + b.width)).symm
      ((BinaryLabelEncoding.prod a b).encode (first, second)) (Fin.castAdd b.width index) =
        (BinaryBasis.bigEndianEquiv a.width).symm (a.encode first) index :=
  BinaryBasis.bigEndianEquiv_prod_left _ _ index

private lemma pair_right {A B : Type} (a : BinaryLabelEncoding A) (b : BinaryLabelEncoding B)
    (first : A) (second : B) (index : Fin b.width) :
    (BinaryBasis.bigEndianEquiv (a.width + b.width)).symm
      ((BinaryLabelEncoding.prod a b).encode (first, second)) (Fin.natAdd a.width index) =
        (BinaryBasis.bigEndianEquiv b.width).symm (b.encode second) index :=
  BinaryBasis.bigEndianEquiv_prod_right _ _ index

private lemma pair_left_read {A B : Type} (a : BinaryLabelEncoding A) (b : BinaryLabelEncoding B)
    (first second : A) (rightFirst rightSecond : B) (index : Fin a.width)
    (read : (BinaryBasis.bigEndianEquiv a.width).symm (a.encode first) index =
      (BinaryBasis.bigEndianEquiv a.width).symm (a.encode second) index) :
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod a b).width).symm
      ((BinaryLabelEncoding.prod a b).encode (first, rightFirst)) (Fin.castAdd b.width index) =
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod a b).width).symm
      ((BinaryLabelEncoding.prod a b).encode (second, rightSecond)) (Fin.castAdd b.width index) :=
  (pair_left a b first rightFirst index).trans
    (read.trans (pair_left a b second rightSecond index).symm)

private lemma pair_right_read {A B : Type} (a : BinaryLabelEncoding A) (b : BinaryLabelEncoding B)
    (leftFirst leftSecond : A) (first second : B) (index : Fin b.width)
    (read : (BinaryBasis.bigEndianEquiv b.width).symm (b.encode first) index =
      (BinaryBasis.bigEndianEquiv b.width).symm (b.encode second) index) :
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod a b).width).symm
      ((BinaryLabelEncoding.prod a b).encode (leftFirst, first)) (Fin.natAdd a.width index) =
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod a b).width).symm
      ((BinaryLabelEncoding.prod a b).encode (leftSecond, second)) (Fin.natAdd a.width index) :=
  (pair_right a b leftFirst first index).trans
    (read.trans (pair_right a b leftSecond second index).symm)

private abbrev wordsEncoding (w : Nat) :=
  BinaryLabelEncoding.prod (finIdentity (w + 1)) (finIdentity (w + 1))

private abbrev operandsEncoding (w : Nat) :=
  BinaryLabelEncoding.prod (wordsEncoding w) BinaryLabelEncoding.bool

private abbrev coreEncoding (w : Nat) :=
  BinaryLabelEncoding.prod (finIdentity (w + 1)) (operandsEncoding w)

private lemma word_top_read (w : Nat) (b next : Word (w + 1))
    (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w) (index : Fin (w + 1))
    (zero : index.val = 0) :
    (BinaryBasis.bigEndianEquiv (w + 1)).symm b index =
      (BinaryBasis.bigEndianEquiv (w + 1)).symm next index := by
  have top : index.rev.val = w := by rw [Fin.val_rev, zero]; omega
  apply finTwoEquiv.injective
  simp only [BinaryBasis.bigEndianEquiv_symm_value, Equiv.apply_symm_apply]
  rw [top, Nat.testBit_eq_false_of_lt hb, Nat.testBit_eq_false_of_lt hn]

private lemma words_target_frame (w : Nat) (a b next : Word (w + 1))
    (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w)
    (index : Fin (wordsEncoding w).width)
    (outside : index.val ≤ w + 1 ∨ 2 * (w + 1) ≤ index.val) :
    (BinaryBasis.bigEndianEquiv (wordsEncoding w).width).symm
      ((wordsEncoding w).encode (a, b)) index =
    (BinaryBasis.bigEndianEquiv (wordsEncoding w).width).symm
      ((wordsEncoding w).encode (a, next)) index := by
  change Fin ((w + 1) + (w + 1)) at index
  revert outside
  refine Fin.addCases (m := w + 1) (n := w + 1)
    (fun source _outside => ?_) (fun target outside => ?_) index
  · exact pair_left_read (finIdentity (w + 1)) (finIdentity (w + 1))
      a a b next source rfl
  · refine pair_right_read (finIdentity (w + 1)) (finIdentity (w + 1))
      a a b next target ?_
    have zero : target.val = 0 := by
      have bounded := target.isLt
      change (w + 1) + target.val ≤ w + 1 ∨
        2 * (w + 1) ≤ (w + 1) + target.val at outside
      omega
    exact word_top_read w b next hb hn target zero

private lemma operands_target_frame (w : Nat) (a b next : Word (w + 1)) (flag : Bool)
    (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w)
    (index : Fin (operandsEncoding w).width)
    (outside : index.val ≤ w + 1 ∨ 2 * (w + 1) ≤ index.val) :
    (BinaryBasis.bigEndianEquiv (operandsEncoding w).width).symm
      ((operandsEncoding w).encode ((a, b), flag)) index =
    (BinaryBasis.bigEndianEquiv (operandsEncoding w).width).symm
      ((operandsEncoding w).encode ((a, next), flag)) index := by
  change Fin ((wordsEncoding w).width + BinaryLabelEncoding.bool.width) at index
  revert outside
  refine Fin.addCases (m := (wordsEncoding w).width) (n := BinaryLabelEncoding.bool.width)
    (fun words outside => ?_) (fun selected _outside => ?_) index
  · refine pair_left_read (wordsEncoding w) .bool (a, b) (a, next) flag flag words ?_
    exact words_target_frame w a b next hb hn words outside
  · exact pair_right_read (wordsEncoding w) .bool (a, b) (a, next) flag flag selected rfl

private lemma core_target_frame (w : Nat) (p a b next : Word (w + 1)) (flag : Bool)
    (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w)
    (index : Fin (coreEncoding w).width)
    (outside : index.val ≤ 2 * (w + 1) ∨ 3 * (w + 1) ≤ index.val) :
    (BinaryBasis.bigEndianEquiv (coreEncoding w).width).symm
      ((coreEncoding w).encode (p, ((a, b), flag))) index =
    (BinaryBasis.bigEndianEquiv (coreEncoding w).width).symm
      ((coreEncoding w).encode (p, ((a, next), flag))) index := by
  change Fin ((w + 1) + (operandsEncoding w).width) at index
  revert outside
  refine Fin.addCases (m := w + 1) (n := (operandsEncoding w).width)
    (fun modulus _outside => ?_) (fun operands outside => ?_) index
  · exact pair_left_read (finIdentity (w + 1)) (operandsEncoding w) p p
      ((a, b), flag) ((a, next), flag) modulus rfl
  · refine pair_right_read (finIdentity (w + 1)) (operandsEncoding w) p p
      ((a, b), flag) ((a, next), flag) operands ?_
    apply operands_target_frame w a b next flag hb hn operands
    change (w + 1) + operands.val ≤ 2 * (w + 1) ∨
      3 * (w + 1) ≤ (w + 1) + operands.val at outside
    omega

private lemma native_target_frame (w : Nat) (p a b next : Word (w + 1))
    (flag dirty : Bool) (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w)
    (index : Fin (nativeEncoding (w + 1)).width)
    (outside : index.val ≤ 2 * (w + 1) ∨ 3 * (w + 1) ≤ index.val) :
    (BinaryBasis.bigEndianEquiv (nativeEncoding (w + 1)).width).symm
      ((nativeEncoding (w + 1)).encode ((p, ((a, b), flag)), dirty)) index =
    (BinaryBasis.bigEndianEquiv (nativeEncoding (w + 1)).width).symm
      ((nativeEncoding (w + 1)).encode ((p, ((a, next), flag)), dirty)) index := by
  change Fin (BinaryLabelEncoding.prod (coreEncoding w) .bool).width at index
  change (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod (coreEncoding w) .bool).width).symm
    ((BinaryLabelEncoding.prod (coreEncoding w) .bool).encode ((p, ((a, b), flag)), dirty))
      index =
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod (coreEncoding w) .bool).width).symm
      ((BinaryLabelEncoding.prod (coreEncoding w) .bool).encode ((p, ((a, next), flag)), dirty))
        index
  revert outside
  refine Fin.addCases (m := (coreEncoding w).width) (n := BinaryLabelEncoding.bool.width)
    (fun core outside => ?_) (fun last _outside => ?_) index
  · refine pair_left_read (coreEncoding w) .bool
      (p, ((a, b), flag)) (p, ((a, next), flag)) dirty dirty core ?_
    exact core_target_frame w p a b next flag hb hn core outside
  · exact pair_right_read (coreEncoding w) .bool
      (p, ((a, b), flag)) (p, ((a, next), flag)) dirty dirty last rfl

private lemma inputs_target_frame (w count : Nat) (p a b next : Word (w + 1))
    (flag dirty : Bool) (saved : Saved count) (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w)
    (index : Fin (Bank.inputEncoding (w + 1) count).width)
    (outside : index.val ≤ 2 * (w + 1) ∨ 3 * (w + 1) ≤ index.val) :
    (BinaryBasis.bigEndianEquiv (Bank.inputEncoding (w + 1) count).width).symm
      ((Bank.inputEncoding (w + 1) count).encode
        (Bank.inputSeed (w + 1) count ((p, ((a, b), flag)), dirty) saved)) index =
    (BinaryBasis.bigEndianEquiv (Bank.inputEncoding (w + 1) count).width).symm
      ((Bank.inputEncoding (w + 1) count).encode
        (Bank.inputSeed (w + 1) count ((p, ((a, next), flag)), dirty) saved)) index := by
  induction count with
  | zero => exact native_target_frame w p a b next flag dirty hb hn index outside
  | succ count ih =>
      change Saved count × (Bool × Bool) at saved
      let prior := Bank.inputEncoding (w + 1) count
      change Fin (prior.width + ExternalWord.flags.width) at index
      change (BinaryBasis.bigEndianEquiv (prior.width + ExternalWord.flags.width)).symm
        ((BinaryLabelEncoding.prod prior ExternalWord.flags).encode
          (Bank.inputSeed (w + 1) count ((p, ((a, b), flag)), dirty) saved.1, saved.2)) index =
        (BinaryBasis.bigEndianEquiv (prior.width + ExternalWord.flags.width)).symm
          ((BinaryLabelEncoding.prod prior ExternalWord.flags).encode
            (Bank.inputSeed (w + 1) count ((p, ((a, next), flag)), dirty) saved.1, saved.2)) index
      revert outside
      refine Fin.addCases (m := prior.width) (n := ExternalWord.flags.width)
        (fun original outside => ?_) (fun _saved _outside => ?_) index
      · exact pair_left_read prior ExternalWord.flags _ _ saved.2 saved.2 original
          (ih saved.1 original outside)
      · exact pair_right_read prior ExternalWord.flags _ _ saved.2 saved.2 _saved rfl

private lemma fixed_prefix_frame {A B : Type} (a : BinaryLabelEncoding A)
    (b : BinaryLabelEncoding B) (fixed : A) (left right : B)
    (outside : Nat → Prop)
    (same : ∀ i : Fin b.width, outside (a.width + i.val) →
      (BinaryBasis.bigEndianEquiv b.width).symm (b.encode left) i =
        (BinaryBasis.bigEndianEquiv b.width).symm (b.encode right) i)
    (index : Fin (BinaryLabelEncoding.prod a b).width) (free : outside index.val) :
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod a b).width).symm
      ((BinaryLabelEncoding.prod a b).encode (fixed, left)) index =
    (BinaryBasis.bigEndianEquiv (BinaryLabelEncoding.prod a b).width).symm
      ((BinaryLabelEncoding.prod a b).encode (fixed, right)) index := by
  revert free
  exact Fin.addCases (m := a.width) (n := b.width)
    (fun i _ => pair_left_read a b fixed fixed left right i rfl)
    (fun i h => pair_right_read a b fixed fixed left right i (same i h)) index

private def targetInputs (w : Nat) (p a b : Word (w + 1))
    (dirty : Bool) (saved : Saved w) : Bank.Inputs (w + 1) w :=
  Bank.inputSeed (w + 1) w ((p, ((a, b), false)), dirty) saved

private lemma bank_target_frame (w : Nat) (p a b next : Word (w + 1))
    (dirty : Bool) (saved : Saved w) (hb : b.val < 2 ^ w) (hn : next.val < 2 ^ w)
    (index : Fin (RuntimeCoordinates.bankEncoding w).width)
    (outside : index.val ≤ w * (w + 1) + 2 * (w + 1) ∨
      w * (w + 1) + 3 * (w + 1) ≤ index.val) :
    (BinaryBasis.bigEndianEquiv (RuntimeCoordinates.bankEncoding w).width).symm
      ((RuntimeCoordinates.bankEncoding w).encode
        (Bank.zeroHistory (w + 1) w,
          targetInputs w p a b dirty saved)) index =
    (BinaryBasis.bigEndianEquiv (RuntimeCoordinates.bankEncoding w).width).symm
      ((RuntimeCoordinates.bankEncoding w).encode
        (Bank.zeroHistory (w + 1) w,
          targetInputs w p a next dirty saved)) index := by
  let outsideTarget (i : Nat) :=
    i ≤ w * (w + 1) + 2 * (w + 1) ∨ w * (w + 1) + 3 * (w + 1) ≤ i
  refine fixed_prefix_frame (Bank.historyEncoding (w + 1) w)
    (Bank.inputEncoding (w + 1) w) (Bank.zeroHistory (w + 1) w)
    (targetInputs w p a b dirty saved)
    (targetInputs w p a next dirty saved)
    outsideTarget ?_ index outside
  intro original free
  apply inputs_target_frame w w p a b next false dirty saved hb hn original
  rw [Bank.history_width] at free
  exact free.imp Nat.le_of_add_le_add_left Nat.le_of_add_le_add_left

private lemma workspace_outside_target (w : Nat)
    (index : Fin (RuntimeWorkspace.widthBudget w)) :
    RuntimeCoordinates.workspaceIndex w index ≤ w * (w + 1) + 2 * (w + 1) ∨
      w * (w + 1) + 3 * (w + 1) ≤ RuntimeCoordinates.workspaceIndex w index := by
  have bounded := index.isLt
  unfold RuntimeWorkspace.widthBudget at bounded
  unfold RuntimeCoordinates.workspaceIndex
  split_ifs <;> omega

private lemma bank_read_same {Data : Type} {encoding : BinaryLabelEncoding Data}
    (onto : Function.Surjective encoding.encode) (position : Fin encoding.width)
    {first last : Data}
    (preserved : (BinaryBasis.bigEndianEquiv encoding.width).symm (encoding.encode first)
        position =
      (BinaryBasis.bigEndianEquiv encoding.width).symm (encoding.encode last) position) :
    (fullBit onto position).get first = (fullBit onto position).get last := by
  have same := congrArg finTwoEquiv preserved
  simp only [BinaryBasis.bigEndianEquiv_symm_value, Equiv.apply_symm_apply] at same
  have endian : (WireAddress.bitIndex position).val = position.rev.val := by
    rw [WireAddress.bitIndex_val, Fin.val_rev]
    omega
  change (encoding.encode first).val.testBit (WireAddress.bitIndex position).val =
    (encoding.encode last).val.testBit (WireAddress.bitIndex position).val
  rw [endian]
  exact same

/-- Canonical target replacement preserves every real workspace system. -/
lemma native_workspace_restored {w capacity : Nat} (within : Nat.le w capacity)
    (ports : RuntimeCoordinates.Ports) (state : RuntimeWorkspace.Data w × Frame.Raw capacity)
    (p a b : Word (w + 1)) (dirty : Bool) (saved : Saved w)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ (w + 1))
    (input : ((RuntimeNative.placement within ports).grouping state).1 =
      (Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w ((p, ((a, b), false)), dirty) saved)) :
    (stepList (RuntimeNative.gates within ports) state).1 = state.1 := by
  let next := productWord p a b (by omega) (savedValue w saved)
  have nextBound : next.val < p.val := Nat.mod_lt _ (by omega)
  have modulusBound : p.val ≤ 2 ^ w := by
    have twice : 2 * p.val ≤ 2 ^ w * 2 := by
      simpa only [pow_succ] using padded
    omega
  have output := congrArg Prod.fst
    (RuntimeNative.canonical_product within ports state p a b dirty saved ha hb padded input)
  apply state_eq_of_get_eq (RuntimeNative.workspace_total w)
  intro observed
  let index : Fin (RuntimeWorkspace.widthBudget w) :=
    (finCongr (RuntimeWorkspace.encoding_width w)) observed.wire
  let position := (finCongr (RuntimeCoordinates.bankEncoding_width w)).symm
    (RuntimeCoordinates.bankPicks w (Sum.inl index))
  let sourceBit := fullBit (RuntimeNative.source_total w) position
  let targetBit := prodLeftBit (RuntimeWorkspace.encoding w) (Frame.encoding capacity) observed
  have sameWire : (RuntimeCoordinates.bankSubsystem within ports).wires sourceBit.wire =
      targetBit.wire := by
    change (RuntimeCoordinates.bankSubsystem within ports).wires
      ((finCongr (RuntimeCoordinates.bankEncoding_width w)).symm
        (RuntimeCoordinates.bankPicks w (Sum.inl index))) =
      Fin.castAdd (Frame.encoding capacity).width observed.wire
    erw [RuntimeCoordinates.bankSubsystem_workspace]
    apply Fin.ext
    rfl
  have first := (RuntimeCoordinates.bankSubsystem within ports).full_source_read
    (RuntimeNative.source_total w) (RuntimeNative.target_total w capacity)
    sourceBit targetBit sameWire state
  have last := (RuntimeCoordinates.bankSubsystem within ports).full_source_read
    (RuntimeNative.source_total w) (RuntimeNative.target_total w capacity)
    sourceBit targetBit sameWire (stepList (RuntimeNative.gates within ports) state)
  change sourceBit.get ((RuntimeNative.placement within ports).grouping state).1 =
    observed.get state.1 at first
  change sourceBit.get ((RuntimeNative.placement within ports).grouping
    (stepList (RuntimeNative.gates within ports) state)).1 =
      observed.get (stepList (RuntimeNative.gates within ports) state).1 at last
  rw [input] at first
  rw [output] at last
  have outside : position.val ≤ w * (w + 1) + 2 * (w + 1) ∨
      w * (w + 1) + 3 * (w + 1) ≤ position.val := workspace_outside_target w index
  have preserved := bank_target_frame w p a b next dirty saved
    (hb.trans_le modulusBound) (nextBound.trans_le modulusBound) position outside
  have read := bank_read_same (RuntimeNative.source_total w) position preserved
  exact last.symm.trans (read.symm.trans first)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
