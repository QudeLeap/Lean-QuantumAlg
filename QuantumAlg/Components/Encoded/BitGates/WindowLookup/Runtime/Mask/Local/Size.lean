/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Load
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pivot
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Parallel
import Lean.Elab.Tactic.Omega

/-! # Exact stored sizes of the actual copy range, center, and parallel layer -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

namespace MaskLoad

private lemma forRange_size {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (width : Nat) (body : Fin width → Circuit model ctx ctx false)
    (unit : ∀ index, (body index).size = 1) :
    (Circuit.forRange width body).size = 2 * width + 1 := by
  induction width with
  | zero => rfl
  | succ width ih =>
      change 1 + (body 0).size +
        (Circuit.forRange width (fun index => body index.succ)).size = _
      rw [unit, ih _ (fun index => unit index.succ)]
      omega

/-- The fixed native copy sequence charges every constructor. -/
lemma code_size {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    {services : ClassicalOracleModel} {width : Nat}
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin width → CWriteRef ctx .bit) :
    (code (oracles := oracles) (services := services) source output).size = 2 * width + 1 :=
  forRange_size width (copy source output) (fun _ => rfl)

end MaskLoad

namespace MaskPivot

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {count : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (selector : EncodedBit encoding) (target : Fin count → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (flags : Fin count → CInputRef ctx .bit)

/-- Charge all fixed first-flag arms and the literal H/CNOT/H phase child. -/
lemma code_size (phase : Bool) :
    (code (oracles := oracles) (services := services)
      physical sameWires selector target outside flags phase).size =
      2 + count * (if phase then 8 else 4) := by
  rw [code, MaskSelection.size_eq]
  have arms (index : Fin count) :
      1 + (selectedGate (oracles := oracles) (services := services)
        physical sameWires selector target outside phase index).size =
        if phase then 8 else 4 := by
    change 1 + (1 + (gate physical sameWires selector target outside phase index).size) = _
    unfold gate
    rw [unitaryOfEqualWires_size]
    cases phase <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl
  simp only [arms, MaskPair.constant_sum, List.length_ofFn]
  rfl

end MaskPivot

namespace MaskParallel.Tree

variable {oracles : OracleModel}

/-- Count all real interval dispatches and all actual parallel constructors. -/
def storedSize : {ctx : RuntimeCtx .quantum} → Tree ctx → Nat
  | _, .empty _ => 2
  | _, .interval node => 2 + node.leftWidth * (3 + node.rightWidth * 4)
  | _, .pair _ first second => 1 + first.storedSize + second.storedSize

/-- The fixed partition's stored size includes every local branch, including disabled gates. -/
lemma code_size {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) :
    (tree.code (oracles := oracles) services).size = tree.storedSize := by
  induction tree generalizing services with
  | empty ctx => rfl
  | interval node =>
      exact MaskPair.code_size node.physical node.sameWires node.left node.right
        node.apart node.first node.second
  | @pair left right separate first second firstSize secondSize =>
      change 1 + (first.code (oracles := oracles) services).size +
        (second.code (oracles := oracles) .empty).size = _
      rw [firstSize, secondSize]
      rfl

end MaskParallel.Tree

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
