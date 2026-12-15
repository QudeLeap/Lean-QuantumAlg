/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Native.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Complete fixed-bit choice between recorded native words

The actual stored bit selects two fixed circuits. Their individual paths remain
in the corresponding sum arm, with all original Store, Hidden, History and
Reference information. No caller-supplied quantum semantics is introduced.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- An actual stored-bit choice preserves the complete proved records of both fixed children. -/
lemma nativeRecord_ifBit (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) (trueWord falseWord : Store ctx → List (GateSpec encoding))
    (trueRecord : Store ctx → whenTrue.Path) (falseRecord : Store ctx → whenFalse.Path)
    (trueEquation : NativeRecord physical sameWires whenTrue trueWord trueRecord)
    (falseEquation : NativeRecord physical sameWires whenFalse falseWord falseRecord) :
    NativeRecord physical sameWires (.ifBit input whenTrue whenFalse)
      (fun store => if (store.read input).toBool then trueWord store else falseWord store)
      (fun store => if (store.read input).toBool then Sum.inl (trueRecord store)
        else Sum.inr (falseRecord store)) := by
  intro environment reference history _ initial
  have partEquation (choice : Bool)
      (part : State ctx reference (services.HiddenState × history)) :
      Circuit.conditionalClassicalPart environment whenTrue whenFalse choice part =
        (part.applyUnitary fun entry => UnitaryOperator.prodTensor
          ((native physical sameWires
            (if choice then trueWord entry.1 else falseWord entry.1)).matrix environment.quantum)
          (1 : UnitaryOperator reference)).mapClassical (fun entry =>
            (entry.1, (entry.2.1, (entry.2.2,
              if choice then Sum.inl (trueRecord entry.1)
                else Sum.inr (falseRecord entry.1))))) := by
    cases choice with
    | false =>
        simp only [Circuit.conditionalClassicalPart, falseEquation environment, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
    | true =>
        simp only [Circuit.conditionalClassicalPart, trueEquation environment, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  rw [Circuit.execute_ifBit_classical_block]
  simp only [partEquation, ExecutionState.mapClassical_block_matrix,
    ExecutionState.applyUnitary_block]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  rw [Finset.sum_eq_single (entry.1.read input).toBool]
  · simp only [ExecutionState.selectClassical_block, ite_true]
    by_cases matching : (entry.1, (entry.2.1, (entry.2.2,
        if (entry.1.read input).toBool then Sum.inl (trueRecord entry.1)
          else Sum.inr (falseRecord entry.1)))) = result
    · simp only [ite_eq_left matching]
    · simp only [ite_eq_right matching]
  · intro choice _ different
    rw [ExecutionState.selectClassical_block, ite_eq_right (Ne.symm different)]
    simp only [DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
      Matrix.mul_zero, Matrix.zero_mul, ite_self]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
