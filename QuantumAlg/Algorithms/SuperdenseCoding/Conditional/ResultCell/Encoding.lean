/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Partition
import all QuantumAlg.Algorithms.SuperdenseCoding.Geometry
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Measurement.Cells.Laws
import all QuantumAlg.Core.Execution.Trace

/-! # Reusing the existing measurement cells for the two disjoint encoding layers -/

namespace QuantumAlg.SuperdenseCoding.Execution

open QuantumAlg.Execution Gate Gate.ClassicalMask

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def binaryCopyApplication {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.finite 2)) (output : CWriteRef ctx (.finite 2)) :
    BitWord.model.Application ctx where
  token := ⟨.finite 2, .finite 2, .copyBinaryOutcome⟩
  input := input
  output := output

private def binaryCopy {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.finite 2)) (output : CWriteRef ctx (.finite 2)) :
    Circuit controlledModel ctx ctx false :=
  .classical (binaryCopyApplication input output)

/-- The actual paid copy retains all reference blocks and writes one existing binary cell. -/
private lemma binaryCopy_execute {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.finite 2)) (output : CWriteRef ctx (.finite 2))
    (environment : controlledModel.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (controlledModel.HiddenState × History)) :
    (binaryCopy input output).execute environment Reference state =
      state.mapClassical fun entry =>
        let value := entry.1.read input
        (entry.1.write output value, (entry.2.1, (entry.2.2, value))) := by
  refine (Circuit.execute_classical_mapClassical (model := controlledModel)
    (allowAllocation := false) environment (binaryCopyApplication input output) id
    (fun _ => rfl) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- A binary-slot reuse charges the ordinary native one-bit copy coordinate. -/
private lemma binaryCopy_event {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.finite 2)) (output : CWriteRef ctx (.finite 2))
    (path : (binaryCopy input output).Path) :
    (binaryCopy input output).eventTrace path = [.classicalOperation (.bit .copy)] := rfl

private def encoderSlot (count : Nat) (index : Fin count) :
    CWriteRef (context count) (.finite 2) :=
  resultCell count (wireIndex index 0)

private lemma encoderSlot_key_injective (count : Nat) :
    Function.Injective (fun index => (encoderSlot count index).key) := by
  intro first second same
  have positions := MeasurementCells.reference_key_injective (inputContext count) 2
    (width count) same
  have pairs := finProdFinEquiv.injective (Fin.cast_injective (width_eq count).symm positions)
  exact congrArg Prod.fst pairs

private def encoderSource (count : Nat) (second : Bool) (index : Fin count) :
    CInputRef (context count) (.finite 2) :=
  if second then .second (.vectorGet (messageInput count) index)
  else .first (.vectorGet (messageInput count) index)

/-- All controls are loaded explicitly into disjoint pre-existing cells. -/
private def loadEncoderSlots (count : Nat) (second : Bool) :
    Circuit controlledModel (context count) (context count) false :=
  Circuit.forRange count fun index =>
    binaryCopy (encoderSource count second index) (encoderSlot count index)

private def aliceWires (count : Nat) : Fin count ↪ Fin (context count).systemCount where
  toFun block := position count (wireIndex block 0)
  inj' := by
    intro first second same
    have indices := (position count).injective same
    have pair := finProdFinEquiv.injective
      (Fin.cast_injective (width_eq count).symm indices)
    exact congrArg Prod.fst pair

private abbrev controlQubits (count : Nat) (index : Fin count) :
    ((context count).quantumLayout.wire (aliceWires count index)).dimension = 2 :=
  position_dimension count (wireIndex index 0)

private abbrev resultControlLeaves (count : Nat) :=
  roleLeavesOfForm .outcome (aliceWires count) (controlQubits count) (encoderSlot count)

private abbrev resultControlFrame (count : Nat) :=
  roleFrameOfForm .outcome (aliceWires count) (controlQubits count) (encoderSlot count)

private abbrev resultControlCovers (count : Nat) :=
  rolePartitionOfForm_covers .outcome (aliceWires count) (controlQubits count)
    (encoderSlot count) (encoderSlot_key_injective count)

private abbrev resultControlView (count : Nat) := QuantumLayoutView.atomize (context count)

private abbrev resultCellMask (count : Nat) (gate : UnitaryOperator (Qubits 1)) :=
  nativePartition (resultControlView count) (resultControlLeaves count) (resultControlFrame count)
    (resultControlCovers count) gate

/-- The outcome selector reads only one original measurement destination per child. -/
private def outcomeEncodingLayer (count : Nat) (second : Bool)
    (operator : UnitaryOperator (Qubits 1)) :
    Circuit controlledModel (context count) (context count) false :=
  (loadEncoderSlots count second).seq (resultCellMask count operator)

end

end QuantumAlg.SuperdenseCoding.Execution
