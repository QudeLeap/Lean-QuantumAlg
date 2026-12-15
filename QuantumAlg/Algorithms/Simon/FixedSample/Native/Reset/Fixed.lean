/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset.Target
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Physical
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Resources
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Size
import QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Fixed parallel Simon corrections from the existing outcome cells

Each binary result controls two literal arms on its original physical qubit.
The tree has linear stored size and one quantum layer. No result is copied,
no new cell is allocated, and every prior classical and reference record is
preserved by the complete execution equation.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset

open Execution Gate.ClassicalMask

noncomputable section

variable {oracles : OracleModel}
variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n count : Nat)

/-- The actual fixed parallel tree consumes the same finite-two cells written by measurement. -/
def fixedCorrection (half : Fin 2) :
    Circuit (nativeModel oracles) (context base noQuantum n count)
      (context base noQuantum n count) false :=
  outcomeCorrection (target base noQuantum n count half) (cells base noQuantum n count)
    (cells_distinct base noQuantum n count) oracles BitWord.model .empty

/-- Every X/identity arm and both physical placement wrappers contribute to the static size. -/
lemma fixedCorrection_size (half : Fin 2) :
    (fixedCorrection (oracles := oracles) base noQuantum n count half).size = 6 * n + 3 :=
  outcomeCorrection_size (target base noQuantum n count half) (cells base noQuantum n count)
    (cells_distinct base noQuantum n count) oracles BitWord.model .empty

/-- The real parallel tree retains the one-layer quantum-time upper bound. -/
lemma fixedCorrection_quantumTime_le (half : Fin 2)
    (path : (fixedCorrection (oracles := oracles) base noQuantum n count half).Path) :
    (fixedCorrection (oracles := oracles) base noQuantum n count half).quantumTime path ≤ 1 :=
  outcomeCorrection_quantumTime_le (target base noQuantum n count half)
    (cells base noQuantum n count) (cells_distinct base noQuantum n count)
    oracles BitWord.model .empty path

/-- Only the selected native X gates occur; direct outcome reads add no classical operations. -/
lemma fixedCorrection_resourcePool (half : Fin 2)
    (path : (fixedCorrection (oracles := oracles) base noQuantum n count half).Path) :
    ∃ selected ≤ n,
      (fixedCorrection (oracles := oracles) base noQuantum n count half).resourcePool path =
        selected • ResourcePool.singleton (model := nativeModel oracles) (.gate .singleQubit) :=
  outcomeCorrection_resourcePool (target base noQuantum n count half)
    (cells base noQuantum n count) (cells_distinct base noQuantum n count)
    oracles BitWord.model .empty path

/-- The original retained cells and both bank halves give the complete resident peak. -/
lemma fixedCorrection_peakResidentSpace (half : Fin 2)
    (path : (fixedCorrection (oracles := oracles) base noQuantum n count half).Path) :
    (fixedCorrection (oracles := oracles) base noQuantum n count half).peakResidentSpace path =
      (context base noQuantum n count).residentSpace :=
  outcomeCorrection_peakResidentSpace (target base noQuantum n count half)
    (cells base noQuantum n count) (cells_distinct base noQuantum n count)
    oracles BitWord.model .empty path

/-- Auxiliary storage retains the original roles without adding or reclassifying any cell. -/
lemma fixedCorrection_peakAuxiliarySpace (half : Fin 2)
    (path : (fixedCorrection (oracles := oracles) base noQuantum n count half).Path) :
    (fixedCorrection (oracles := oracles) base noQuantum n count half).peakAuxiliarySpace path =
      (context base noQuantum n count).auxiliarySpace :=
  outcomeCorrection_peakAuxiliarySpace (target base noQuantum n count half)
    (cells base noQuantum n count) (cells_distinct base noQuantum n count)
    oracles BitWord.model .empty path

open scoped Classical in
/-- The complete selected record preserves every original Store, reference, and history block. -/
lemma fixedCorrection_execute (half : Fin 2) (environment : (nativeModel oracles).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context base noQuantum n count) Reference (Unit × History)) :
    (fixedCorrection (oracles := oracles) base noQuantum n count half).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((target base noQuantum n count half).nativeMaskOperator environment.quantum
          (fun index => decide
            ((entry.1.read
              (.storage (cells base noQuantum n count index).toCStorageRef)).toFin = 1)))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1,
            (entry.2.2, outcomeSelectedPath (target base noQuantum n count half)
              (cells base noQuantum n count) (cells_distinct base noQuantum n count)
              oracles BitWord.model .empty entry.1))) := by
  exact (outcomeCorrection_execute_nativeMask (target base noQuantum n count half)
    (cells base noQuantum n count) (cells_distinct base noQuantum n count)
    oracles BitWord.model .empty environment Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset
