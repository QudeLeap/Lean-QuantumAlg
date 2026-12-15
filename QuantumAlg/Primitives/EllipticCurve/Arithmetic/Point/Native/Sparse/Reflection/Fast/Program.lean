/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.Fast.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.MAU.Addition.TTK.Reflection.Controlled.Placement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set

/-! # TTK reflection using the two original payloads and a retained dirty bit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseReflection.Fast

noncomputable section

open EncodedBit WindowLookup MAU.Addition
open MAU.Inversion.SharedEEA

attribute [local irreducible] WireSubsystem.complementWidth layout

variable (w : Nat) (positive : 0 < w)

private lemma control_outside :
    (Call.Phase.Enable.flag w positive).wire ∉ Set.range (subsystem w).wires := by
  intro inside
  rcases selected w inside with ⟨i, h⟩ | ⟨i, h⟩
  · exact Call.Phase.Enable.word_ne w positive .work1 i h.symm
  · exact Call.Phase.Enable.word_ne w positive .work2 i h.symm

private lemma borrowed_outside : (Frame.workBit w).wire ∉ Set.range (subsystem w).wires := by
  intro inside
  have original := MAU.Inversion.SharedEEA.encoding_width w
  have scan := Scanned.encoding_width w
  rcases selected w inside with ⟨i, h⟩ | ⟨i, h⟩ <;>
    have values := congrArg Fin.val h <;>
    rw [WordPort.bit_wire, Frame.workBit_wire] at values <;>
    simp only [WordPort.physicalIndex] at values <;> omega

def controlBit := saved w (Call.Phase.Enable.flag w positive) (control_outside w positive)
def borrowedBit := saved w (Frame.workBit w) (borrowed_outside w)

lemma control_borrowed_ne : (controlBit w positive).wire ≠ (borrowedBit w).wire := by
  apply saved_ne
  intro same
  have values := congrArg Fin.val same
  rw [Call.Phase.Enable.flag_wire, Frame.workBit_wire] at values
  have original := MAU.Inversion.SharedEEA.encoding_width w
  have scan := Scanned.encoding_width w
  omega

/-- The exact physical update when only Work2 changes. -/
private lemma replace_target (state : Frame.Raw w) (value : Fin (2 ^ w)) :
    (layout w).grouping.symm
      ((((layout w).grouping state).1.1, value), ((layout w).grouping state).2) =
      resultSetConstant (Call.Phase.Sparse.word w .work2) value state := by
  let out := (layout w).grouping.symm
    ((((layout w).grouping state).1.1, value), ((layout w).grouping state).2)
  have grouped : (layout w).grouping out =
      ((((layout w).grouping state).1.1, value), ((layout w).grouping state).2) :=
    (layout w).grouping.apply_symm_apply _
  have target : Frame.work2 out = value := by rw [← grouped_work2 w out, grouped]
  have first : Frame.work1 out = Frame.work1 state := by
    rw [← grouped_work1 w out, ← grouped_work1 w state, grouped]
  symm
  apply resultSetConstant_eq_of_readouts (Frame.encoding_surjective w)
    (Call.Phase.Sparse.word w .work2) (WordPort.bit_index_injective w .work2)
  · intro i
    exact (WordPort.bit_get w .work2 i out).trans
      (congrArg (fun v : Fin (2 ^ w) => v.val.testBit i.val) target)
  · intro observed outside
    by_cases inside : observed.wire ∈ Set.range (subsystem w).wires
    · rcases selected w inside with ⟨i, h⟩ | ⟨i, h⟩
      · rw [← eq_of_wire_eq (WordPort.work1.bit w i) observed h,
          WordPort.bit_get, WordPort.bit_get]
        exact congrArg (fun v : Fin (2 ^ w) => v.val.testBit i.val) first
      · exact False.elim (outside i h)
    · exact (saved_get w observed inside out).symm.trans
        (by rw [grouped]; exact saved_get w observed inside state)

variable (constant : Fin (2 ^ w))

def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding w).width).toQuantum :=
  (layout w).place (TTK.Reflection.Controlled.program (restEncoding w) w constant
    (controlBit w positive) (borrowedBit w) (control_borrowed_ne w positive))

def reflectedWord (state : Frame.Raw w) : Fin (2 ^ w) :=
  if (Call.Phase.Enable.flag w positive).get state then
    TTK.Reflection.reflected constant (Frame.work2 state) else Frame.work2 state

/-- No restrictions are imposed on control, borrowed work, metadata or unrelated payloads. -/
lemma program_apply_clean (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw w) (clean : Frame.work1 state = TTK.Reflection.zero w) :
    (program w positive constant).applyNormalized environment (Call.Phase.Sparse.ket state) =
      Call.Phase.Sparse.ket (resultSetConstant (Call.Phase.Sparse.word w .work2)
        (reflectedWord w positive constant state) state) := by
  have first := (grouped_work1 w state).trans clean
  have input : (layout w).grouping.symm
      ((TTK.Reflection.zero w, Frame.work2 state), ((layout w).grouping state).2) = state := by
    rw [← first, ← grouped_work2 w state]
    exact (layout w).grouping.symm_apply_apply state
  have placed := TTK.Reflection.Controlled.placed_program_apply_clean
    (restEncoding w) w constant (controlBit w positive) (borrowedBit w)
    (control_borrowed_ne w positive) (layout w) environment
    (Frame.work2 state) ((layout w).grouping state).2
  have control : (controlBit w positive).get ((layout w).grouping state).2 =
      (Call.Phase.Enable.flag w positive).get state :=
    saved_get w _ (control_outside w positive) state
  rw [input, control, ← first, replace_target] at placed
  exact placed

end
end SparseReflection.Fast
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
