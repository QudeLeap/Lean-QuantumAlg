/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Arithmetic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Sign.Resources

/-! # Event counts and duration for both modes of the selected arithmetic -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit

lemma instructionProgram_quantumTime (width : Nat) (positive : 1 ≤ width)
    (signed coefficient : Bool) :
    (instructionProgram width positive signed coefficient).evaluatedEventDepth
        Resource.Event.quantumDuration =
      2 * (ControlledArithmeticToggle.program width positive signed coefficient).evaluatedEventDepth
          Resource.Event.quantumDuration +
        (arithmeticBody width positive signed coefficient).evaluatedEventDepth
          Resource.Event.quantumDuration := by
  change (ControlledArithmeticToggle.program width positive signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration +
    ((arithmeticBody width positive signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration +
      (ControlledArithmeticToggle.program width positive signed coefficient).evaluatedEventDepth
        Resource.Event.quantumDuration) = _
  omega

/-- The two actual selected guards retain the full native body prefix between them. -/
lemma instructionProgram_nativePool (width : Nat) (positive : 1 ≤ width)
    (signed coefficient : Bool) :
    (instructionProgram width positive signed coefficient).eventCost =
      2 • (ControlledArithmeticToggle.program width positive signed coefficient).eventCost +
        (arithmeticBody width positive signed coefficient).eventCost := by
  change (ControlledArithmeticToggle.program width positive signed coefficient).eventCost +
      ((arithmeticBody width positive signed coefficient).eventCost +
        (ControlledArithmeticToggle.program width positive signed coefficient).eventCost) = _
  abel

/-- Both source instructions and the actual selected Sign word occur in this exact order. -/
lemma arithmeticProgram_nativePool (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    (arithmeticProgram width positive coefficient).eventCost =
      (instructionProgram width positive (!coefficient) coefficient).eventCost +
        ((ControlledSourceWord.program width
          (ControlledArithmeticBlocks.signGates width coefficient)).eventCost +
            (instructionProgram width positive coefficient coefficient).eventCost) := rfl

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
