/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Load.Events
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.NativeEvents
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Resources
import all QuantumAlg.Core.Base.Accounting.OracleWeight

/-! # Neither half of the actual charged lookup adds measurements or preparations -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat) (event : Resource.Event (Model (oracles := oracles) (services := services)))
  (notClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
  (notGate : ∀ coordinate, event ≠ .gate coordinate)

include notClassical notGate

private lemma leaf_count_zero (top : Bool) (label : Fin (2 ^ addressWidth))
    (path : (leaf (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height top label).Path) :
    ResourcePool.count event ((leaf source frame target physical sameWires placement cells distinct
      height top label).resourcePool path) = 0 := by
  unfold leaf MaskControlled.fromRow at path ⊢
  rw [Circuit.resourcePool_count_seq,
    MaskLoad.count_zero_of_nonclassical _ _ event notClassical]
  suffices absent : event ∉ (MaskControlled.controlled (oracles := oracles) (services := services)
      physical sameWires placement cells distinct (frame.stack ⟨addressWidth, by omega⟩)
      target.word.bit (fun bit => Ne.symm (target.outsideStack bit _))
        height false).eventTrace path.2 by
    rw [Nat.zero_add]
    exact Multiset.count_eq_zero_of_notMem absent
  intro present
  obtain ⟨coordinate, equal⟩ := MaskControlled.controlled_onlyGates physical sameWires placement
    cells distinct (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
    (fun bit => Ne.symm (target.outsideStack bit _)) height false path.2 event present
  exact notGate coordinate equal

private lemma half_count_zero (top : Bool)
    (path : (half (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height top).Path) :
    ResourcePool.count event ((half source frame target physical sameWires placement cells distinct
      height top).resourcePool path) = 0 := by
  let weight : Resource.Event (Model (oracles := oracles) (services := services)) → Nat :=
    fun current => if current = event then 1 else 0
  have counted := ResourcePool.weightedCount_eq_count_of_indicator weight event (fun _ => rfl)
  have forks : SelectorFrame.hybridForkWeight weight = 0 := by
    simp only [weight, SelectorFrame.hybridForkWeight, Ne.symm (notGate .singleQubit),
      Ne.symm (notGate .toffoli), Ne.symm (notGate .cnot), ite_false, Nat.mul_zero, Nat.zero_add]
  have all := frame.circuitAt_weight_le physical sameWires
    (leaf (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height top) weight 0
    (fun label selected => by
      rw [counted, leaf_count_zero source frame target physical sameWires placement cells distinct
        height event notClassical notGate top label selected])
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) path
  have emptyAllowance : (SelectorTrie.prune addressWidth (fun _ => true)).forks *
      SelectorFrame.hybridForkWeight weight +
        (SelectorTrie.prune addressWidth (fun _ => true)).leaves * 0 = 0 := by
    simp only [forks, Nat.mul_zero, Nat.zero_add]
  exact Nat.eq_zero_of_le_zero ((counted _).symm.le.trans (all.trans_eq emptyAllowance))

/-- The complete loader charges classical copies and gates only, on every actual path. -/
lemma code_count_zero_of_nongate_nonclassical
    (path : (code (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height).Path) :
    ResourcePool.count event ((code source frame target physical sameWires placement cells distinct
      height).resourcePool path) = 0 := by
  have flip (selected : (flipTop (oracles := oracles) (services := services) frame physical
      sameWires).Path) :
      ResourcePool.count event ((flipTop frame physical sameWires).resourcePool selected) = 0 :=
    ResourcePool.count_singleton_of_ne (notGate .singleQubit) 1
  unfold code at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq,
    flip, flip, half_count_zero source frame target physical sameWires placement cells distinct
      height
      event notClassical notGate false,
    half_count_zero source frame target physical sameWires placement cells distinct height
      event notClassical notGate true]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
