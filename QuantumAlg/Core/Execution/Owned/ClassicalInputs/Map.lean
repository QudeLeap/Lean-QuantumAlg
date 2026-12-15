/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Owned.ClassicalInputs
public import QuantumAlg.Core.Algorithm.ClassicalOp.Input.Map
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs
import all QuantumAlg.Core.Algorithm.ClassicalOp.Input.Map

/-! # Structural storage mapping through an actual owned-layout extension -/

namespace QuantumAlg.CInputRef

/-- Owned preparation lifts exactly the storage leaves of the original structural input. -/
public lemma input_mapStorage_underOwnedLayout {ctx : RuntimeCtx .quantum}
    {shape : CShape} (input : CInputRef ctx shape) (key : StorageKey)
    {count : Nat} (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    mapStorage (fun ref => ref.underOwnedLayout key layout fresh disjoint) input =
      input.underOwnedLayout key layout fresh disjoint := by
  induction input with
  | storage ref => rfl
  | product left right leftIH rightIH => exact congrArg₂ product leftIH rightIH
  | fixedVector entries entriesIH => exact congrArg fixedVector (funext entriesIH)
  | first input ih => exact congrArg first ih
  | second input ih => exact congrArg second ih
  | vectorGet input index ih => exact congrArg (fun source => vectorGet source index) ih
  | bitsGet input index ih => exact congrArg (fun source => bitsGet source index) ih
  | wordBitGet input index ih => exact congrArg (fun source => wordBitGet source index) ih

end QuantumAlg.CInputRef
