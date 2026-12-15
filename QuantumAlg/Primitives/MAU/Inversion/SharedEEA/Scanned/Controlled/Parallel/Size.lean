/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Forward

/-! # Count the actual stored body, cycle and complete paired EEA program -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open UnitaryCircuit

/-- The one stored body contains all seven source blocks in their original order. -/
lemma bodyProgram_size (width : Nat) (enough : 2 ≤ width.size) :
    (bodyProgram width enough).size =
      6 + (ControlledShiftBlock.program width false).size +
        (arithmeticProgram width (NativeMicrostep.positive_of_enough width enough) false).size +
        (ControlledSignQuotient.program width).size +
        (arithmeticProgram width (NativeMicrostep.positive_of_enough width enough) true).size +
        (ControlledShiftBlock.program width true).size +
        (ControlledPhaseUpdates.program width enough false).size +
        (ControlledPhaseUpdates.program width enough true).size := by
  simp only [bodyProgram, unitaryCircuit_seq_size]
  omega

/-- Every stored cycle contains four complete bodies and its actual boundary. -/
lemma cycleProgram_size (width : Nat) (enough : 2 ≤ width.size) :
    (cycleProgram width enough).size =
      4 + 4 * (bodyProgram width enough).size +
        (ControlledBoundary.program width enough).size := by
  simp only [cycleProgram, unitaryCircuit_seq_size]
  omega

/-- The syntax has one cycle under its iteration node and retains all port words. -/
lemma program_size (modulus : Nat) (nontrivial : 1 < modulus) :
    (program modulus nontrivial).size =
      let enough := PredicateLayout.modulus_length_width modulus nontrivial
      9 + (ControlledInitialization.loadProgram modulus).size +
        (ControlledInitialization.program modulus).size +
        4 * (bodyProgram modulus.size enough).size +
        (ControlledBoundary.program modulus.size enough).size +
        (ControlledCompletion.program modulus).size +
        (ControlledCompletion.unloadProgram modulus).size := by
  simp only [program, unitaryCircuit_seq_size, unitaryCircuit_iterate_size, cycleProgram_size]
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
