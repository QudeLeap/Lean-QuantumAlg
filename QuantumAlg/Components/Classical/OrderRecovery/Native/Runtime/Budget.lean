/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.ResourcePool
public import QuantumAlg.Components.Classical.Model.BitWord.Selection
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Budget
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources

/-!
# Independent allowances of runtime-modulus recovery

The width-only ledger includes original initialization, every possible active
visit and final option packing. Its power allowance counts the actual input
copy rather than the old literal modulus loader. No source data selects a
budget, and inactive paths remain bounded without emitting padded events.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

noncomputable section

/-- One real candidate visit, runtime power, stored comparisons and either cursor update. -/
def visitEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (modulusWidth width : Nat) : ResourcePool model :=
  ResourcePool.ofList (candidateEvents model width) +
    ((Modular.NativePower.Runtime.eventEnvelope model modulusWidth width +
      ResourcePool.ofList (validationEvents model modulusWidth width)) +
      selectionEnvelope model width)

/-- Independent width-only allowance for actual initialization, finite scan and final pack. -/
public def eventEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (modulusWidth phaseBits : Nat) : ResourcePool model :=
  initializationEnvelope model modulusWidth (phaseBits + 1) +
    (ResourcePool.scale (2 * (phaseBits + 1)) (visitEnvelope model modulusWidth (phaseBits + 1)) +
      ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.nominalEncoding (.packOption (phaseBits + 1))))))

/-- Independent serial unit-duration allowance for every real setup, scan and output step. -/
public def unitDepthBound (phaseBits : Nat) : Nat :=
  4 * (phaseBits + 1) + 4 + 2 * (phaseBits + 1) * (15 + 6 * (phaseBits + 1))

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
