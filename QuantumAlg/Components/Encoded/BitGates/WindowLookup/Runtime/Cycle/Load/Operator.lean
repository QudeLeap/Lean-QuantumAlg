/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

/-! # The fixed native lookup observed from the original borrowed table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.CycleParameters

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)

/-- Observe the actual native loader selected by the original Store read. -/
def observedLoader (store : Store ctx) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires parameters.physical.toQuantum ctx.quantumLayout parameters.sameWires
    (splitLookupProgram parameters.lookup parameters.physical .empty
      (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
        parameters.outsideStack)
      (tableValue (store.read parameters.source)) parameters.height)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.CycleParameters
