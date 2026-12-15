/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Input
import all QuantumAlg.Util.Classical.Modular.Basic

/-!
# Actual modulus, control and low-field readouts of the padded query sum

The arithmetic modulus is the independent paid workspace word. Its domain
follows from the supplied fixed-width field specification and the actual
loader output, including a modulus equal to the original field capacity.
Control E and borrowed W are the original point systems. Field payload
readouts use only their selected low bits, without erasing any high payload.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit BinaryLabelEncoding RuntimeCoordinates

variable (w : Nat) (ports : PortAssignment)

/-- Source control is the actual E of the original complete point label. -/
lemma control_read (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((placement w ports).grouping state).1.2.1 =
      (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 := by
  exact (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (ExternalWord.controlBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)))
    (RuntimeControlled.frameBit w (w + 1) (ordinaryControls w ports).control)
    (subsystem_control w ports 0) state

/-- Native lowering borrows the actual W and retains its arbitrary original value. -/
lemma work_read (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((placement w ports).grouping state).1.2.2 = (Frame.workBit (w + 1)).get state.2 := by
  exact (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (ExternalWord.workBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)))
    (RuntimeControlled.frameBit w (w + 1) (ordinaryControls w ports).work)
    (subsystem_control w ports 1) state

/-- Inactive E gives the identity even for noncanonical words and nonzero independent pads. -/
lemma inactive_of_original (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (disabled : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 = false) :
    step w ports state = state :=
  inactive w ports state ((control_read w ports state).trans disabled)

/-- The true point selector survives every active or inactive arithmetic input. -/
lemma control_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get (step w ports state).2 =
      (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 := by
  have retained := congrArg (fun pair => pair.1.2.1) (grouped_step w ports state)
  exact (control_read w ports (step w ports state)).symm.trans
    (retained.trans (control_read w ports state))

/-- The actual W coordinate is restored for every original value and every complete label. -/
lemma work_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (Frame.workBit (w + 1)).get (step w ports state).2 =
      (Frame.workBit (w + 1)).get state.2 := by
  have retained := congrArg (fun pair => pair.1.2.2) (grouped_step w ports state)
  exact (work_read w ports (step w ports state)).symm.trans
    (retained.trans (work_read w ports state))

/-- The native p-bit is the original separate workspace bit, including its real extra high bit. -/
lemma modulus_physical (index : Fin (w + 1)) :
    (subsystem w ports).wires (Fin.castAdd 2
        (MAU.ModularAddition.RuntimeModulus.pbit (w + 1) index).wire) =
      (RuntimeInput.modulusBit w (w + 1) index).wire := by
  let location : Fin (RuntimeWorkspace.widthBudget w) := ⟨w - index.val, by
    unfold RuntimeWorkspace.widthBudget
    omega⟩
  have selected : rootWire w (MAU.ModularAddition.RuntimeModulus.pbit (w + 1) index).wire =
      (finCongr (bankEncoding_width w)).symm (bankPicks w (.inl location)) := by
    apply Fin.ext
    change w * (w + 1) + (w - index.val) = workspaceIndex w location
    simp only [workspaceIndex, location, show w - index.val < w + 1 by omega, ↓reduceIte]
  rw [subsystem_root, selected, bankSubsystem_workspace]
  apply Fin.ext
  rfl

/-- All bits of the arithmetic modulus identify the original full workspace word. -/
lemma modulus_read (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((placement w ports).grouping state).1.1.1.1 = state.1.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (prodLeftBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) ExternalWord.flags
      (MAU.ModularAddition.RuntimeModulus.pbit (w + 1) index))
    (RuntimeInput.modulusBit w (w + 1) index) (modulus_physical w ports index) state
  change (MAU.ModularAddition.RuntimeModulus.pbit (w + 1) index).get
    (((placement w ports).grouping state).1.1) = _ at actual
  rw [MAU.ModularAddition.RuntimeModulus.swap_pbit_get, RuntimeInput.modulusBit_get] at actual
  exact actual

/-- Both operands read actual point field bits and leave the old capacity high bits independent. -/
lemma operand_read (role : Fin 2) (index : Fin w)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (RuntimeReadout.operandBit (w + 1) role ⟨index.val, by omega⟩).get
        (((placement w ports).grouping state).1.1) =
      ((words ports ⟨role.val, by omega⟩).fieldValue w state.2).val.testBit index.val := by
  have actual := (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (prodLeftBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) ExternalWord.flags
      (RuntimeReadout.operandBit (w + 1) role ⟨index.val, by omega⟩))
    (RuntimeReadout.pointOperandBit (Nat.le_succ w) (words ports) role index)
    (subsystem_operand w ports role index) state
  exact actual.trans (WordPort.fieldBit_get (Nat.le_succ w)
    (words ports ⟨role.val, by omega⟩) index state.2)

/-- The original fixed-width specification supplies the full non-strict padded domain. -/
lemma specification_padded (spec : ClassicalAlgorithms.Modular.ModulusSpec w) :
    2 * spec.extendedWord.val ≤ 2 ^ (w + 1) := by
  have fitted := spec.le_capacity
  change spec.modulus ≤ 2 ^ w at fitted
  change 2 * spec.modulus ≤ 2 ^ (w + 1)
  rw [pow_succ]
  omega

/-- The actual charged loader produces exactly the modulus whose padded bound is already proved. -/
lemma loaded_modulus (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1)) :
    let loaded := GateSpec.stepList
      (StoredWordInput.loadGateList (RuntimeInput.modulusWord w (w + 1)) spec.extendedWord
        (List.finRange (w + 1))) (RuntimeWorkspace.zero w, point)
    ((placement w ports).grouping loaded).1.1.1.1 = spec.extendedWord ∧
      2 * (((placement w ports).grouping loaded).1.1.1.1).val ≤ 2 ^ (w + 1) := by
  dsimp only
  have loaded := RuntimeInput.full_load_zero w (w + 1) spec.extendedWord
    (RuntimeWorkspace.zero w).2 point
  have actual := (modulus_read w ports _).trans
    (congrArg (fun label : RuntimeWorkspace.Data w × Frame.Raw (w + 1) => label.1.1) loaded)
  exact ⟨actual, (congrArg (fun value : Fin (2 ^ (w + 1)) => 2 * value.val) actual).trans_le
    (specification_padded w spec)⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
