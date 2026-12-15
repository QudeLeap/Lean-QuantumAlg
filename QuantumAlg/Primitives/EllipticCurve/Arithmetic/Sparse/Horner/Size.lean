/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Resources
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # The complete static syntax of the selected sparse Horner program -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open EncodedBit GateSpec

private lemma foldr_seq_size {count : Nat} {layout : QuantumLayout count}
    (programs : List (UnitaryCircuit AlgorithmGate.model .empty layout)) :
    (programs.foldr UnitaryCircuit.seq
      (UnitaryCircuit.identity AlgorithmGate.model .empty layout)).size =
      1 + programs.length + (programs.map fun program => program.size).sum := by
  induction programs with
  | nil => rfl
  | cons first rest ih =>
      rw [List.foldr_cons, UnitaryCircuit.unitaryCircuit_seq_size, ih,
        List.length_cons, List.map_cons, List.sum_cons]
      omega

private lemma sum_first {wordWidth : Nat} (positive : 0 < wordWidth)
    (values : Fin wordWidth → Nat) (first rest : Nat)
    (laws : ∀ index, values index = if index.val = 0 then first else rest) :
    (List.ofFn values).sum = first + (wordWidth - 1) * rest := by
  cases wordWidth with
  | zero => omega
  | succ count => exact Schedule.first_sum values first rest laws

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

private lemma selected_stage_size (port : MultiplierPort params saved) (separation) :
    (stageProgram params saved port outer separation).size =
      2 * ((ModularAddition.Controlled.controlledAdditionGates params).length + 2) + 1 := by
  rw [stageProgram, Selection.program, gateSpec_programList_size, Selection.gates,
    List.length_append, List.length_append, List.length_cons, List.length_nil,
    operandAdditionGates, List.length_map]
  omega

private lemma doubling_size :
    (operandDoublingProgram params odd saved).size =
      2 * (Doubling.doublingGates params odd).length + 1 := by
  rw [operandDoublingProgram, gateSpec_programList_size, operandDoublingGates,
    List.length_map, List.length_map]

private abbrev selectedSize : Nat :=
  2 * ((ModularAddition.Controlled.controlledAdditionGates params).length + 2) + 1

private abbrev doubledSize : Nat :=
  2 * (Doubling.doublingGates params odd).length + 1

private lemma cleanRound_size (index : Fin (width params)) :
    (cleanRoundProgram params odd saved multiplier outer outerMultiplier index).size =
      if index.val = 0 then selectedSize params else
        1 + doubledSize params odd + selectedSize params := by
  by_cases first : index.val = 0
  · simpa only [cleanRoundProgram, first, ↓reduceIte] using
      selected_stage_size params saved outer (multiplier.ports (highIndex params index))
        (outerMultiplier (highIndex params index))
  · simp only [cleanRoundProgram, first, ↓reduceIte, UnitaryCircuit.unitaryCircuit_seq_size,
      doubling_size, selected_stage_size]

/-- Each actual stage, each sequence and the final identity contributes to the stored tree. -/
lemma cleanProgram_size :
    (cleanProgram params odd saved multiplier outer outerMultiplier).size =
      1 + width params + (selectedSize params +
        (width params - 1) * (1 + doubledSize params odd + selectedSize params)) := by
  rw [cleanProgram_fold, foldr_seq_size, List.length_ofFn, List.map_ofFn]
  apply congrArg (fun total => 1 + width params + total)
  have positive : 0 < width params := by have enough := atLeastTwo params; omega
  exact sum_first positive
    (fun index => (cleanRoundProgram params odd saved multiplier outer
      outerMultiplier index).size) _ _ (cleanRound_size params odd saved multiplier outer
        outerMultiplier)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
