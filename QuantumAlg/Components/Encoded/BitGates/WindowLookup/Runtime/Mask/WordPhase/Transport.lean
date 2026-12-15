/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.OriginalOperator
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Exact
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Package
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys

/-! # Reading the original controlled phase through the extended lexical context -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask MaskParallel

noncomputable section

variable {outer inner : RuntimeCtx .quantum} {columns : Nat}
  (lift : Transport outer inner) (cells : Cells outer (copyShapes columns))

lemma transported_bit (index : Fin columns) :
    (workspaceBit (transportCells lift cells) index).toCStorageRef =
      lift.liftStorage (workspaceBit cells index).toCStorageRef := by
  apply CStorageRef.storageRef_eq_of_key
  rw [lift.liftStorage_key]
  unfold workspaceBit
  erw [workspaceCells_refAt_key (fun _ : Fin columns => CShape.bit) (transportCells lift cells)
    index, workspaceCells_refAt_key (fun _ : Fin columns => CShape.bit) cells index,
    workspaceCells_cellAt_transportCells_ref, lift.liftWrite_key]

variable {caller : Store outer} {store : Store inner}

lemma transported_word (agree : lift.ReadsAs caller store) :
    savedWord (transportCells lift cells) store = savedWord cells caller := by
  apply Fin.ext
  apply congrArg Nat.ofBits
  funext index
  unfold originalFlag
  rw [transported_bit]
  exact congrArg CShape.Value.toBool (agree (.storage (workspaceBit cells index).toCStorageRef))

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}
  (onto : Function.Surjective encoding.encode)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = outer.quantumLayout.wires)
  (same : outer.quantumWires = inner.quantumWires)
  (placement : OwnedTarget outer columns) (extension : WorkspacePrefix outer inner)
  (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (target.bit index).wire).identity)
  (unique : Function.Injective (fun index => (target.bit index).wire))
  (height : Nat) (covered : columns ≤ 2 ^ height)

include onto matching unique covered in
/-- Both real controlled phases use the same saved word and the very same quantum wires. -/
lemma transported_operator (environment : oracles.Interpretation)
    (agree : lift.ReadsAs caller store) :
    MaskControlled.operator (services := services) physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (placement.underPrefix extension) (transportCells lift cells)
      (workspaceCells_transportCells_distinct lift cells distinct)
      selector target.bit outside height true environment store =
    cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
      (MaskControlled.operator (services := services) physical sameWires placement cells distinct
        selector target.bit outside height true environment caller) := by
  let wires := sameWires.trans (quantumLayout_wires_of_quantumWires same)
  rw [MaskControlled.operator_eq_originalWord onto physical wires
    (placement.underPrefix extension) _ _ selector target outside matching unique height covered
      environment store true,
    MaskControlled.operator_eq_originalWord onto physical sameWires placement _ _ selector target
      outside matching unique height covered environment caller true, transported_word _ _ agree]
  exact FixedLookup.placedOfWires_eq_cast physical.toQuantum
    (MaskControlled.originalWord (oracles := oracles) physical selector target outside unique height
      true (savedWord cells caller)) environment outer.identitiesNodup inner.identitiesNodup
    same sameWires wires (register_eq_of_quantumWires same)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
