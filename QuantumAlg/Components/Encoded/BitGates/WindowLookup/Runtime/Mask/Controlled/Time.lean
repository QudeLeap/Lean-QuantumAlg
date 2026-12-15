/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled
import all QuantumAlg.Core.Execution.Circuit
import Lean.Elab.Tactic.Omega

/-! # The real packed row and fixed mask keep the original quantum-time bound -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)

/-- Every fixed path uses at most two parallel passes and one native center. -/
lemma controlled_quantumTime (phase : Bool)
    (path : (controlled (oracles := oracles) (services := services)
      physical sameWires placement cells distinct selector target outside height phase).Path) :
    (controlled physical sameWires placement cells distinct selector target outside
      height phase).quantumTime path ≤ 2 * height + (if phase then 3 else 1) := by
  unfold controlled at path ⊢
  obtain ⟨before, pivot, after⟩ := path
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have first := MaskParallel.allocatedPass_quantumTime placement cells distinct
    height true phase before
  have middle := MaskPivot.quantumTime_le physical sameWires selector target outside
    (flags cells) phase pivot
  have last := MaskParallel.allocatedPass_quantumTime placement cells distinct
    height false phase after
  omega

/-- Reading the real table is paid classically without adding a quantum step. -/
lemma fromRow_quantumTime (source : CInputRef ctx (.unsignedWord width))
    (path : (fromRow (oracles := oracles) (services := services)
      physical sameWires placement cells distinct selector target outside height source).Path) :
    (fromRow physical sameWires placement cells distinct selector target outside
      height source).quantumTime path ≤ 2 * height + 1 := by
  unfold fromRow at path ⊢
  obtain ⟨copied, selected⟩ := path
  rw [Circuit.quantumTime_seq, load_zero_quantumTime, zero_add]
  exact controlled_quantumTime physical sameWires placement cells distinct selector target
    outside height false selected

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
