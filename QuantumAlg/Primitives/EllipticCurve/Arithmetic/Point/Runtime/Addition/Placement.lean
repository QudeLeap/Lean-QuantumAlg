/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Controlled
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.MAU.ModularAddition.RuntimeModulus.Controlled

/-!
# Actual padded modular-addition coordinates on the complete runtime bank

The existing native root supplies its independent modulus, two padded
operand words, reduction bit and borrowed bit. The outer control and work
are the real point E and W. No high bit of an original point payload is
used as padding, and the complete unselected bank remains present.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit BinaryLabelEncoding
open RuntimeCoordinates

private lemma native_width (w : Nat) :
    (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width = 3 * (w + 1) + 2 :=
  MAU.ModularAddition.RuntimeModulus.body_width (w + 1)

/-- The native root is the actual first input block after the real saved-history prefix. -/
def rootWire (w : Nat) :
    Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width ↪
      Fin (bankEncoding w).width where
  toFun index := ⟨w * (w + 1) + index.val, by
    have bounded : index.val < 3 * (w + 1) + 2 :=
      lt_of_lt_of_eq index.isLt (native_width w)
    rw [bankEncoding_width]
    unfold bankWidth
    omega⟩
  inj' := by
    intro first second same
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val same)

/-- The inherited root readout and the selected native source use the very same physical index. -/
lemma rootWire_bit (w : Nat)
    (bit : EncodedBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1))) :
    rootWire w bit.wire = (RuntimeReadout.rootBit w bit).wire := by
  apply Fin.ext
  exact (RuntimeReadout.rootBit_wire w bit).symm

/-- Select source, target and retained third payload from an existing concrete port assignment. -/
def words (ports : PortAssignment) : RuntimeCoordinates.Ports where
  toFun index := if index.val = 0 then ports.source
    else if index.val = 1 then ports.target else ports.multiplier
  inj' := by
    intro first second same
    fin_cases first <;> fin_cases second
    · rfl
    · exact (ports.source_target same).elim
    · exact (ports.source_multiplier same).elim
    · exact (ports.source_target same.symm).elim
    · rfl
    · exact (ports.target_multiplier same).elim
    · exact (ports.source_multiplier same.symm).elim
    · exact (ports.target_multiplier same.symm).elim
    · rfl

/-- Ordinary query arithmetic reads actual E and restores arbitrary original W. -/
def ordinaryControls (w : Nat) (ports : PortAssignment) :
    RuntimeControlled.Ports (Nat.le_succ w) (words ports) where
  control := Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)
  work := Frame.workBit (w + 1)
  control_separate := by
    intro role index
    exact (Call.Phase.Enable.word_ne (w + 1) (Nat.zero_lt_succ w)
      (words ports role) (Frame.Field.index (Nat.le_succ w) index)).symm
  work_separate := RuntimeControlled.suffix_separate (Nat.le_succ w) (words ports)
    (Frame.workBit (w + 1)) (by
      change (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width + (w + 1) ≤ _
      rw [Frame.workBit_wire]
      omega)
  different := by
    intro same
    have positions : (MAU.Inversion.SharedEEA.encoding (w + 1)).width + 1 =
        (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width + (w + 1) + 2 :=
      (Call.Phase.Enable.flag_wire (w + 1) (Nat.zero_lt_succ w)).symm.trans
        ((congrArg Fin.val same).trans (Frame.workBit_wire (w + 1)))
    have original := MAU.Inversion.SharedEEA.encoding_width (w + 1)
    have scanned := MAU.Inversion.SharedEEA.Scanned.encoding_width (w + 1)
    unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth at scanned
    omega

variable (w : Nat) (ports : PortAssignment)

private def nativeWires :
    Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width ↪
      Fin (RuntimeWorkspace.prefixEncoding w (w + 1)).width :=
  (rootWire w).trans (bankSubsystem (Nat.le_succ w) (words ports)).wires

private def controls : Fin 2 ↪ Fin (RuntimeWorkspace.prefixEncoding w (w + 1)).width where
  toFun index := if index.val = 0 then
    (RuntimeControlled.frameBit w (w + 1) (ordinaryControls w ports).control).wire else
    (RuntimeControlled.frameBit w (w + 1) (ordinaryControls w ports).work).wire
  inj' := by
    intro first second same
    fin_cases first <;> fin_cases second
    · rfl
    · exact (RuntimeControlled.lifted_different (Nat.le_succ w) (words ports)
        (ordinaryControls w ports) same).elim
    · exact (RuntimeControlled.lifted_different (Nat.le_succ w) (words ports)
        (ordinaryControls w ports) same.symm).elim
    · rfl

private lemma native_controls_disjoint
    (index : Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width)
    (control : Fin 2) : nativeWires w ports index ≠ controls w ports control := by
  intro same
  fin_cases control
  · exact RuntimeControlled.frameBit_outside (Nat.le_succ w) (words ports)
      (ordinaryControls w ports).control (ordinaryControls w ports).control_separate
      ⟨rootWire w index, same⟩
  · exact RuntimeControlled.frameBit_outside (Nat.le_succ w) (words ports)
      (ordinaryControls w ports).work (ordinaryControls w ports).work_separate
      ⟨rootWire w index, same⟩

private def picks :
    (Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width ⊕ Fin 2) ↪
      Fin (RuntimeWorkspace.prefixEncoding w (w + 1)).width where
  toFun := Sum.elim (nativeWires w ports) (controls w ports)
  inj' := (nativeWires w ports).injective.sumElim (controls w ports).injective
    (native_controls_disjoint w ports)

/-- Every controlled-addition primitive is placed at an existing, injectively named bank wire. -/
def subsystem : WireSubsystem
    (MAU.ModularAddition.RuntimeModulus.Controlled.encoding (w + 1))
    (RuntimeWorkspace.prefixEncoding w (w + 1)) where
  wires := finSumFinEquiv.symm.toEmbedding.trans (picks w ports)

/-- Each native root bit has its original p/source/target/padding/work position. -/
lemma subsystem_root
    (index : Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width) :
    (subsystem w ports).wires (Fin.castAdd 2 index) =
      (bankSubsystem (Nat.le_succ w) (words ports)).wires (rootWire w index) := by
  change picks w ports (finSumFinEquiv.symm (Fin.castAdd 2 index)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The two outer source coordinates are exactly original E and W, not synthetic flags. -/
lemma subsystem_control (index : Fin 2) :
    (subsystem w ports).wires
        (Fin.natAdd (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width index) =
      controls w ports index := by
  change picks w ports (finSumFinEquiv.symm (Fin.natAdd _ index)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma source_total : Function.Surjective
    (MAU.ModularAddition.RuntimeModulus.Controlled.encoding (w + 1)).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _ (RuntimeNative.native_total (w + 1))
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _
      RuntimeNative.bool_total RuntimeNative.bool_total)

/-- Complete source and complement coordinates are derived from the actual physical injection. -/
def placement :=
  (subsystem w ports).full (source_total w) (RuntimeNative.target_total w (w + 1))

/-- Original low field bits are selected while capacity high bits stay outside. -/
lemma subsystem_operand (role : Fin 2) (index : Fin w) :
    (subsystem w ports).wires
        (Fin.castAdd 2 (RuntimeReadout.operandBit (w + 1) role ⟨index.val, by omega⟩).wire) =
      (RuntimeReadout.pointOperandBit (Nat.le_succ w) (words ports) role index).wire := by
  rw [subsystem_root, rootWire_bit]
  exact RuntimeReadout.lowOperandBit_physical (Nat.le_succ w) (words ports) role index

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
