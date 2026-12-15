/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Size

/-! # Size of the actual multiply-accumulate and its source restoration -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open EncodedBit GateSpec Horner

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : RetainedMultiplier params saved) (outer : EncodedBit saved)
  (separate : ∀ index, (operandSavedBit params saved outer).wire ≠
    (operandMultiplierBit params saved (.retained (multiplier.bits index))).wire)

private lemma source_doubling_size :
    (sourceDoublingProgram params odd saved).size = 1 + doubledSize params odd := by
  calc
    _ = 1 + (operandDoublingProgram params odd saved).size :=
      FullPlacement.place_size (sourcePlacement params saved)
        (operandDoublingProgram params odd saved)
    _ = _ := congrArg (fun size : Nat => 1 + size) (doubling_size params odd saved)

private lemma source_inverse_doubling_size :
    (inverseSourceDoublingProgram params odd saved).size = 1 + doubledSize params odd := by
  have intrinsic :
      (operandInverseDoublingProgram params odd saved).size = doubledSize params odd := by
    rw [operandInverseDoublingProgram, gateSpec_programList_size, operandInverseDoublingGates,
      List.length_map, List.length_map, Doubling.inverseDoublingGates, List.length_reverse]
  calc
    _ = 1 + (operandInverseDoublingProgram params odd saved).size :=
      FullPlacement.place_size (sourcePlacement params saved)
        (operandInverseDoublingProgram params odd saved)
    _ = _ := congrArg (fun size : Nat => 1 + size) intrinsic

private lemma round_size (index : Fin (width params)) :
    (forwardRoundProgram params odd saved multiplier outer separate index).size =
      if index.val = 0 then selectedSize params else
        1 + (1 + doubledSize params odd) + selectedSize params := by
  have selected := selected_stage_size params saved outer (.retained (multiplier.bits index))
    (separate index)
  change (stageProgram params saved (.retained (multiplier.bits index)) outer
    (separate index)).size = selectedSize params at selected
  by_cases first : index.val = 0
  · simpa only [forwardRoundProgram, first, ↓reduceIte] using selected
  · simp only [forwardRoundProgram, first, ↓reduceIte, UnitaryCircuit.unitaryCircuit_seq_size,
      source_doubling_size, selected]

private lemma forward_size :
    (forwardProgram params odd saved multiplier outer separate).size =
      1 + width params + (selectedSize params + (width params - 1) *
        (1 + (1 + doubledSize params odd) + selectedSize params)) := by
  rw [forwardProgram_fold, foldr_seq_size, List.length_ofFn, List.map_ofFn]
  apply congrArg (fun total => 1 + width params + total)
  have positive : 0 < width params := by have enough := atLeastTwo params; omega
  exact sum_first positive
    (fun index => (forwardRoundProgram params odd saved multiplier outer separate index).size)
    _ _ (round_size params odd saved multiplier outer separate)

/-- The full MAC stores every selected addition but just one iteration body for cleanup. -/
lemma program_size :
    (program params odd saved multiplier outer separate).size =
      1 + (1 + width params + (selectedSize params + (width params - 1) *
        (1 + (1 + doubledSize params odd) + selectedSize params))) +
        (1 + (1 + doubledSize params odd)) := by
  simp only [program, UnitaryCircuit.unitaryCircuit_seq_size, forward_size, restorationProgram,
    UnitaryCircuit.unitaryCircuit_iterate_size, source_inverse_doubling_size]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate
