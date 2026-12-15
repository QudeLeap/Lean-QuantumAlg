/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset
import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset.Fixed
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Correction.Product
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement

/-!
# Exact operator correspondence for the fixed Simon correction

Every original outcome cell controls its own native X gate. The fixed
parallel tree has the same full operator as the corresponding member of
the original parallel correction family, for any complete caller store.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset

open Execution Gate.ClassicalMask

noncomputable section

variable {oracles : OracleModel}
variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n count : Nat)

/-- The two constructions agree as complete physical operators, including all spectators. -/
lemma correction_matrix_eq_nativeMask (half : Fin 2)
    (value : CShape.Value (.fixedVector n (.finite 2))) (environment : oracles.Interpretation) :
    (correction (oracles := oracles) base noQuantum n count half value).matrix environment =
      (target base noQuantum n count half).nativeMaskOperator environment
        (QubitReadouts.mask value) := by
  let physical := (UnitaryCircuit.addressPermutation (Gate.HadamardLayer.layout n)
    (context base noQuantum n count).quantumLayout
      (positions base noQuantum n count half)).toEmbedding
  let placement := UnitaryCircuit.relocatedPlacement (Gate.HadamardLayer.layout n)
    (context base noQuantum n count).quantumLayout (positions base noQuantum n count half)
    (dimensions base noQuantum n count half)
  rw [correction, UnitaryCircuit.placeAt_matrix, UnitaryCircuit.operatorAt]
  change placement.liftOperator
    ((ZReset.BankParallel.Correction.layer oracles n (QubitReadouts.mask value)).matrix
      environment) = _
  rw [ZReset.BankParallel.Correction.layer_lift_nativeProduct
    (context base noQuantum n count).quantumLayout oracles physical n placement]
  unfold OwnedTarget.nativeMaskOperator
  congr 1
  congr 1
  funext index
  cases QubitReadouts.mask value index with
  | false => rfl
  | true =>
      have same :
          (⟨placement.position index, congrArg QuantumWire.dimension (placement.wire_eq index)⟩ :
            {wire : Fin (context base noQuantum n count).systemCount //
              ((context base noQuantum n count).quantumLayout.wire wire).dimension = 2}) =
            ⟨(target base noQuantum n count half).contextPosition index,
              (target base noQuantum n count half).ownedTarget_contextPosition_qubit index⟩ :=
        Subtype.ext (target_contextPosition base noQuantum n count half index).symm
      exact congrArg
        (fun wire : {wire : Fin (context base noQuantum n count).systemCount //
            ((context base noQuantum n count).quantumLayout.wire wire).dimension = 2} =>
          (Gate.singleQubitAt (context base noQuantum n count).quantumLayout oracles Gate.XOp
            wire.val wire.property).matrix environment) same

/-- Reading the vector view is exactly the collection of the actual existing outcome-cell reads. -/
lemma stored_mask_eq (store : Store (context base noQuantum n count)) :
    QubitReadouts.mask (store.read (QubitReadouts.input (cells base noQuantum n count))) =
      fun index => decide
        ((store.read (.storage (cells base noQuantum n count index).toCStorageRef)).toFin = 1) := by
  funext index
  change decide
    ((store.read (.storage (cells base noQuantum n count index).toCStorageRef)).toFin.val = 1) = _
  simp only [Fin.ext_iff]
  rfl

open scoped Classical in
/-- The actual fixed correction retains its full path and the original complete unitary action. -/
lemma fixedCorrection_execute_correction (half : Fin 2)
    (environment : (nativeModel oracles).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (context base noQuantum n count) Reference (Unit × History)) :
    (fixedCorrection (oracles := oracles) base noQuantum n count half).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((correction (oracles := oracles) base noQuantum n count half
          (entry.1.read (QubitReadouts.input (cells base noQuantum n count)))).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1,
            (entry.2.2, outcomeSelectedPath (target base noQuantum n count half)
              (cells base noQuantum n count) (cells_distinct base noQuantum n count)
              oracles BitWord.model .empty entry.1))) := by
  simpa only [correction_matrix_eq_nativeMask, stored_mask_eq] using
    fixedCorrection_execute base noQuantum n count half environment Reference state

end

end QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset
