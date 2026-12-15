/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.Initial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Ports

/-!
# Complete readouts of the original reused backward result

The actual reused initial label is obtained by the same physical A/Y
regrouping in reverse. The saved physical word therefore reads as its
numerical reversal on A. X, intrinsic history, pool and C/N/W keep their
original roles; the numerator is zero because the original initial A
payload is zero. All equalities are symbolic in the intrinsic width.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

private lemma reverseWord_zero (width : Nat) :
    WorkspaceReuse.reverseWord (0 : Fin (2 ^ width)) = 0 := by
  have reversed : (0#width).reverse = 0#width := by
    apply BitVec.eq_of_getMsbD_eq
    intro index _
    simp only [BitVec.getMsbD_reverse, BitVec.getLsbD_zero, BitVec.getMsbD_zero]
  change BitVec.equivFin (0#width).reverse = 0
  rw [reversed]
  rfl

private lemma grouping_symm_largeWord (width : Nat) (state : Scanned.OutputCopy.Data width) :
    WorkspaceReuse.largeWord ((WorkspaceReuse.placement width).grouping.symm state) =
      WorkspaceReuse.reverseWord state.2 := by
  have actual := WorkspaceReuse.grouping_numerator width
    ((WorkspaceReuse.placement width).grouping.symm state)
  rw [Equiv.apply_symm_apply] at actual
  have reversed := congrArg WorkspaceReuse.reverseWord actual
  rw [WorkspaceReuse.reverseWord_reverseWord] at reversed
  exact reversed.symm

private lemma grouping_symm_numerator (width : Nat) (state : Scanned.OutputCopy.Data width) :
    ((WorkspaceReuse.placement width).grouping.symm state).2 =
      WorkspaceReuse.reverseWord (WorkspaceReuse.largeWord state) := by
  have actual := WorkspaceReuse.grouping_largeWord width
    ((WorkspaceReuse.placement width).grouping.symm state)
  rw [Equiv.apply_symm_apply] at actual
  have reversed := congrArg WorkspaceReuse.reverseWord actual
  rw [WorkspaceReuse.reverseWord_reverseWord] at reversed
  exact reversed.symm

variable (modulus : Nat) (input saved : Fin (2 ^ modulus.size))
  (pool : Pool modulus.size) (flags : ControlledResidentFrame.Flags)

/-- Original complete A reads the numerical reversal of the actual saved physical word. -/
lemma reusedInitial_work1 :
    Frame.work1 (ControlledResidentReuse.initial modulus input saved pool flags) =
      WorkspaceReuse.reverseWord saved := by
  change WorkspaceReuse.largeWord
    ((WorkspaceReuse.placement modulus.size).grouping.symm
      (ControlledResident.initial modulus input saved pool flags).1) =
    WorkspaceReuse.reverseWord saved
  have actual := grouping_symm_largeWord modulus.size
    (ControlledResident.initial modulus input saved pool flags).1
  rw [ControlledResident.initial_numerator] at actual
  exact actual

/-- The complete original Work2 payload returns to the actual supplied intrinsic input. -/
lemma reusedInitial_work2 :
    Frame.work2 (ControlledResidentReuse.initial modulus input saved pool flags) = input := by
  have actual := WorkspaceReuse.grouping_secondWord modulus.size
    ((WorkspaceReuse.placement modulus.size).grouping.symm
      (ControlledResident.initial modulus input saved pool flags).1)
  rw [Equiv.apply_symm_apply] at actual
  have read := congrArg (fun word : BitVec (modulus.size + 3) =>
    BitVec.equivFin (word.reverse.setWidth modulus.size)) actual.symm
  exact read.trans (ControlledResident.initial_value modulus input saved pool flags)

/-- Every original register field outside the saved A payload has its true initial value. -/
lemma reusedInitial_register (bit : EncodedBit (SharedEEA.encoding modulus.size))
    (outside : modulus.size ≤ bit.wire.val) :
    bit.get (ControlledResidentReuse.initial modulus input saved pool flags).1.1.1 =
      bit.get (ControlledResident.initial modulus input saved pool flags).1.1.1 := by
  have actual := WorkspaceReuse.grouping_original_read modulus.size
    ((WorkspaceReuse.placement modulus.size).grouping.symm
      (ControlledResident.initial modulus input saved pool flags).1) bit outside
  rw [Equiv.apply_symm_apply] at actual
  exact actual.symm

/-- The complete original address, prefix and conjunction pool is returned unchanged. -/
lemma reusedInitial_pool :
    (ControlledResidentReuse.initial modulus input saved pool flags).1.1.2 = pool :=
  WorkspaceReuse.grouping_symm_pool modulus.size
    (ControlledResident.initial modulus input saved pool flags).1

/-- Original C, N and W survive the physical A/Y regrouping as the same tuple. -/
lemma reusedInitial_flags :
    (ControlledResidentReuse.initial modulus input saved pool flags).2 = flags := rfl

/-- The initial source A payload is zero on every original physical position. -/
lemma initial_work1_zero :
    Frame.work1 (ControlledResident.initial modulus input saved pool flags) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  change (BitVec.setWidth modulus.size
    (ControlledResident.initial modulus input saved pool flags).1.1.1.firstWord.reverse).getLsbD
      index.val = (0 : Nat).testBit index.val
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_reverse]
  simp only [index.isLt, decide_true, Bool.true_and, Nat.zero_testBit]
  exact InitialPortProgram.inputFrame_large_bit modulus input index

/-- The reused initial Y is exactly zero; saved A has not been erased or reinterpreted. -/
lemma reusedInitial_numerator :
    Frame.numerator (ControlledResidentReuse.initial modulus input saved pool flags) = 0 := by
  have actual := grouping_symm_numerator modulus.size
    (ControlledResident.initial modulus input saved pool flags).1
  change Frame.numerator (ControlledResidentReuse.initial modulus input saved pool flags) =
    WorkspaceReuse.reverseWord (Frame.work1
      (ControlledResident.initial modulus input saved pool flags)) at actual
  rw [initial_work1_zero, reverseWord_zero] at actual
  exact actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
