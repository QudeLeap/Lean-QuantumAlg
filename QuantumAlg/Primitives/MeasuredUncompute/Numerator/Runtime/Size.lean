/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Runtime
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Runtime.Frame
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-! # Stored syntax of the measured numerator runtime placement -/

namespace QuantumAlg.MeasuredUncompute

open Execution MAU.Inversion.SharedEEA

noncomputable section

/-- Both actual layout placements add a constructor beneath execution. -/
lemma NumeratorRuntime.code_size (width : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty (InverseRuntimeFrame.source width))
    (allowAllocation : Bool := true) :
    (NumeratorRuntime.code width body allowAllocation).size = 3 + body.size := by
  have moved : (InverseRuntimeFrame.program width body).size = 1 + body.size := by
    unfold InverseRuntimeFrame.program
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  have placed : (NumeratorRuntime.program width body).size =
      1 + (InverseRuntimeFrame.program width body).size := by
    unfold NumeratorRuntime.program
    exact unitaryOfEqualWires_size _ _ _ _
  change 1 + (NumeratorRuntime.program width body).size = _
  rw [placed, moved]
  omega

end

end QuantumAlg.MeasuredUncompute
