/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Resources

/-! # Exact counts of the actual w-addition and w-1-doubling native Horner tree -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

private lemma clean_count (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (doubleCount addCount : Nat)
    (doubleLaw : ResourcePool.count focus (Doubling.doublingProgram params odd).eventCost =
      doubleCount)
    (addLaw : ∀ port separation, ResourcePool.count focus
      (stageProgram params saved port outer separation).eventCost = addCount) :
    ResourcePool.count focus
        (cleanProgram params odd saved multiplier outer outerMultiplier).eventCost =
      width params * addCount + (width params - 1) * doubleCount := by
  refine (Schedule.scan_count (w := width params) focus
    (operandDoublingProgram params odd saved)
    (fun i => stageProgram params saved (multiplier.ports i.rev) outer
      (outerMultiplier i.rev)) addCount (fun _ => addLaw _ _)).trans ?_
  rw [operandDoubling_eventCost, doubleLaw]

/-- Native accounting charges every complete selected addition and every unconditional doubling. -/
lemma cleanProgram_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (cleanProgram params odd saved multiplier outer outerMultiplier).eventCost =
      width params *
        (ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
          (Controlled.controlledAdditionProgram params).eventCost + 2) +
      (width params - 1) *
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
          (Doubling.doublingProgram params odd).eventCost :=
  clean_count params odd saved multiplier outer outerMultiplier (.gate .toffoli) _ _ rfl
    (fun port separation => stage_toffoli_count params saved port outer separation)

lemma cleanProgram_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (cleanProgram params odd saved multiplier outer outerMultiplier).eventCost =
      width params *
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
          (Controlled.controlledAdditionProgram params).eventCost +
      (width params - 1) *
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
          (Doubling.doublingProgram params odd).eventCost :=
  clean_count params odd saved multiplier outer outerMultiplier (.gate .cnot) _ _ rfl
    (fun port separation => stage_cnot_count params saved port outer separation)

lemma cleanProgram_x_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (cleanProgram params odd saved multiplier outer outerMultiplier).eventCost =
      width params *
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
          (Controlled.controlledAdditionProgram params).eventCost +
      (width params - 1) *
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
          (Doubling.doublingProgram params odd).eventCost :=
  clean_count params odd saved multiplier outer outerMultiplier (.gate .singleQubit) _ _ rfl
    (fun port separation => stage_x_count params saved port outer separation)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
