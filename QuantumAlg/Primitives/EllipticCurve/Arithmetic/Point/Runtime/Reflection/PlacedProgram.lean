/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Reflection.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Controlled
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.NativeWord

/-!
# Uniform runtime reflection on the original paid workspace and complete point frame

The original quantum p word is an operand, not a parameter selecting code.
Only X is reflected. The actual point E controls the same uniform native list,
and original point W supplies restored dirty work. All paired/complement
coordinates, including original modulus/history/padding, remain present.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace RuntimeReflection.Physical
noncomputable section

open EncodedBit BinaryLabelEncoding GateSpec
open QuantumAlg.MAU.Addition

private lemma frame_outside (w : Nat) (bit : EncodedBit (Frame.encoding (w + 1)))
    (separate : ∀ index, (WordPort.work2.bit (w + 1) index).wire ≠ bit.wire) :
    (RuntimeControlled.frameBit w (w + 1) bit).wire ∉ Set.range (subsystem w).wires := by
  rintro ⟨index, same⟩
  obtain ⟨side, rfl⟩ :=
    (finSumFinEquiv : Fin (w + 1) ⊕ Fin (w + 1) ≃ Fin ((w + 1) + (w + 1))).surjective index
  cases side with
  | inl position =>
      have here := wordPairSubsystem_left (words w).addend (words w).target
        (words w).addendDistinct (words w).targetDistinct (words w).separate position
      have values := congrArg Fin.val (here.symm.trans same)
      change (RuntimeInput.modulusBit w (w + 1) position.rev).wire.val =
        (RuntimeWorkspace.encoding w).width + bit.wire.val at values
      rw [RuntimeInput.modulusBit_wire] at values
      have size := RuntimeWorkspace.encoding_width w
      unfold RuntimeWorkspace.widthBudget at size
      omega
  | inr position =>
      have here := wordPairSubsystem_right (words w).addend (words w).target
        (words w).addendDistinct (words w).targetDistinct (words w).separate position
      have values := congrArg Fin.val (here.symm.trans same)
      change (RuntimeWorkspace.encoding w).width +
          (WordPort.work2.bit (w + 1) position.rev).wire.val =
        (RuntimeWorkspace.encoding w).width + bit.wire.val at values
      exact separate position.rev (Fin.ext (Nat.add_left_cancel values))

private lemma work_separate (w : Nat) (index : Fin (w + 1)) :
    (WordPort.work2.bit (w + 1) index).wire ≠ (Frame.workBit (w + 1)).wire := by
  intro same
  have before := RuntimeControlled.payload_before_suffix (Nat.le_refl (w + 1)) .work2 index
  have bound : (WordPort.work2.bit (w + 1) index).wire.val <
      (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width + (w + 1) := by
    simpa only [WordPort.fieldBit_full] using before
  have values := congrArg Fin.val same
  rw [Frame.workBit_wire] at values
  omega

private lemma frame_control_work_ne (w : Nat) :
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).wire ≠
      (Frame.workBit (w + 1)).wire := by
  intro same
  have values := congrArg Fin.val same
  rw [Call.Phase.Enable.flag_wire, Frame.workBit_wire] at values
  have scanned : (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width =
      (MAU.Inversion.SharedEEA.encoding (w + 1)).width +
        (((w + 1).size + 1) + (((w + 1).size + 1) + 1)) := rfl
  rw [scanned] at values
  omega

private def retained (w : Nat)
    (bit : EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)))
    (outside : bit.wire ∉ Set.range (subsystem w).wires) : EncodedBit (restEncoding w) :=
  finIdentityBit (subsystem w).complementWidth
    (Fintype.equivFin (subsystem w).Complement ⟨bit.wire, outside⟩)

private lemma retained_get (w : Nat)
    (bit : EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)))
    (outside : bit.wire ∉ Set.range (subsystem w).wires)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (retained w bit outside).get ((layout w).grouping state).2 = bit.get state :=
  (subsystem w).full_complement_read (source_total w) (RuntimeNative.target_total w (w + 1))
    bit outside state

private def control (w : Nat) : EncodedBit (restEncoding w) :=
  retained w (RuntimeControlled.frameBit w (w + 1)
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)))
    (frame_outside w _ (fun index =>
      (Call.Phase.Enable.word_ne (w + 1) (Nat.zero_lt_succ w) .work2 index).symm))

private def work (w : Nat) : EncodedBit (restEncoding w) :=
  retained w (RuntimeControlled.frameBit w (w + 1) (Frame.workBit (w + 1)))
    (frame_outside w _ (work_separate w))

private lemma control_work_ne (w : Nat) : (control w).wire ≠ (work w).wire := by
  intro same
  have indexEq :
      Fintype.equivFin (subsystem w).Complement
        ⟨(RuntimeControlled.frameBit w (w + 1)
          (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w))).wire,
          frame_outside w _ (fun index =>
            (Call.Phase.Enable.word_ne (w + 1) (Nat.zero_lt_succ w) .work2 index).symm)⟩ =
      Fintype.equivFin (subsystem w).Complement
        ⟨(RuntimeControlled.frameBit w (w + 1) (Frame.workBit (w + 1))).wire,
          frame_outside w _ (work_separate w)⟩ := same
  have wires := congrArg Subtype.val
    ((Fintype.equivFin (subsystem w).Complement).injective indexEq)
  apply frame_control_work_ne w
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val wires)

/-- This same uniform code does not receive a modulus value, table or quantum input as syntax. -/
def program (w : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeWorkspace.prefixEncoding w (w + 1)).width).toQuantum :=
  (layout w).place (RuntimeReflection.program (restEncoding w) (w + 1)
    (control w) (work w) (control_work_ne w))

def step (w : Nat) : RuntimeWorkspace.Data w × Frame.Raw (w + 1) →
    RuntimeWorkspace.Data w × Frame.Raw (w + 1) :=
  (layout w).step (stepList (RuntimeReflection.gates (restEncoding w) (w + 1)
    (control w) (work w) (control_work_ne w)))

lemma realizes (w : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeWorkspace.prefixEncoding w (w + 1))
      (program w) environment (step w) :=
  (layout w).place_realizes (realizesList (QubitLayout.canonical _) .empty _ environment)

/-- Every complete physical input has the exact full pair plus retained-complement output. -/
lemma grouped_step (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (layout w).grouping (step w state) =
      if (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 then
        ((((layout w).grouping state).1.1,
          TTK.Reflection.reflected ((layout w).grouping state).1.1
            ((layout w).grouping state).1.2), ((layout w).grouping state).2)
      else (layout w).grouping state := by
  change (layout w).grouping ((layout w).grouping.symm _) = _
  rw [Equiv.apply_symm_apply, RuntimeReflection.gates_step, control, retained_get]
  rfl

lemma retained_state (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((layout w).grouping (step w state)).2 = ((layout w).grouping state).2 := by
  rw [grouped_step]
  split <;> rfl

/-- The original loaded quantum modulus remains exactly the same full word. -/
lemma modulus_preserved (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (step w state).1.1 = state.1.1 := by
  have actual := congrArg (fun pair : TTK.Registers (w + 1) × Rest w => pair.1.1)
    (grouped_step w state)
  simpa only [apply_ite, ite_self, grouping_modulus] using actual

/-- The entire physical X word is updated while its runtime modulus is retained. -/
lemma target_word (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    Frame.work2 (step w state).2 =
      if (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 then
        TTK.Reflection.reflected state.1.1 (Frame.work2 state.2) else Frame.work2 state.2 := by
  have actual := congrArg (fun pair : TTK.Registers (w + 1) × Rest w => pair.1.2)
    (grouped_step w state)
  simpa only [apply_ite, grouping_modulus, grouping_target] using actual

/-- Canonical full X gives p-minus-one-minus-X under the same real E, without a static p. -/
lemma target_value (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (canonical : (Frame.work2 state.2).val < state.1.1.val) :
    (Frame.work2 (step w state).2).val =
      if (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 then
        state.1.1.val - 1 - (Frame.work2 state.2).val else (Frame.work2 state.2).val := by
  rw [target_word]
  cases selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2
  · rfl
  · exact RuntimeReflection.reflected_value state.1.1 (Frame.work2 state.2) canonical

/-- Inactive inputs include zero/invalid modulus and arbitrary complete flags/workspace. -/
lemma inactive (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (disabled : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2 = false) :
    step w state = state := by
  apply (layout w).grouping.injective
  rw [grouped_step, disabled]
  rfl

lemma eventTrace (w : Nat) : (program w).eventTrace =
    (RuntimeReflection.program (restEncoding w) (w + 1)
      (control w) (work w) (control_work_ne w)).eventTrace :=
  (layout w).place_eventTrace _

lemma nativeWord (w : Nat) : (program w).nativeWord =
    (RuntimeReflection.program (restEncoding w) (w + 1)
      (control w) (work w) (control_work_ne w)).nativeWord.map
        (NativeInstruction.relabel (layout w).nativeAddressMap) :=
  (layout w).place_nativeWord _

end
end RuntimeReflection.Physical
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
