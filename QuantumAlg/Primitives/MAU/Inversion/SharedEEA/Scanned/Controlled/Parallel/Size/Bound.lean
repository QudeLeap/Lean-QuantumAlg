/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Arithmetic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Boundary
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Selection
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Serial

/-! # A capacity-independent syntax bound for the original controlled EEA schedule -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

/-- A serial gate word stores one sequencing node per leaf and a final identity. -/
private def serialNodes {n : Nat} {layout : QuantumLayout n}
    (word : UnitaryCircuit AlgorithmGate.model .empty layout) : Nat :=
  2 * word.evaluatedEventDepth Resource.Event.quantumDuration + 1

private def arithmeticNodes (w : Nat) (positive : 1 ≤ w) (coefficient : Bool) : Nat :=
  16 * (arithmeticProgram w positive coefficient).eventCost.card + (1635 + 24 * w.size)

private def bodyNodes (w : Nat) (enough : 2 ≤ w.size) : Nat :=
  let positive := NativeMicrostep.positive_of_enough w enough
  6 + serialNodes (ControlledShiftBlock.program w false) +
    arithmeticNodes w positive false +
    (4 * (ControlledSignQuotient.program w).eventCost.card + 87) +
    arithmeticNodes w positive true + serialNodes (ControlledShiftBlock.program w true) +
    serialNodes (ControlledPhaseUpdates.program w enough false) +
    serialNodes (ControlledPhaseUpdates.program w enough true)

private lemma body_nodes_le (w : Nat) (enough : 2 ≤ w.size) :
    (bodyProgram w enough).size ≤ bodyNodes w enough := by
  let positive := NativeMicrostep.positive_of_enough w enough
  rw [bodyProgram_size]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add_left (shift_size_time w false).le 6)
              (arithmetic_size w positive false))
            (sign_quotient w))
          (arithmetic_size w positive true))
        (shift_size_time w true).le)
      (phase_size_time w enough false).le)
    (phase_size_time w enough true).le

/-- One stored cycle contains four bodies and a boundary, independently of its repeat count. -/
def syntaxLimit (p : Nat) (nontrivial : 1 < p) : Nat :=
  let enough := PredicateLayout.modulus_length_width p nontrivial
  9 + serialNodes (ControlledInitialization.loadProgram p) +
    serialNodes (ControlledInitialization.program p) + 4 * bodyNodes p.size enough +
    (6 * (ControlledBoundary.program p.size enough).eventCost.card + 370) +
    serialNodes (ControlledCompletion.program p) +
    serialNodes (ControlledCompletion.unloadProgram p)

lemma program_size_le (p : Nat) (nontrivial : 1 < p) :
    (program p nontrivial).size ≤ syntaxLimit p nontrivial := by
  let enough := PredicateLayout.modulus_length_width p nontrivial
  rw [program_size]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add_left (load_size_time p).le 9)
            (initialization_size_time p).le)
          (Nat.mul_le_mul_left 4 (body_nodes_le p.size enough)))
        (boundary_size p.size enough))
      (completion_size_time p).le)
    (unload_size_time p).le

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
