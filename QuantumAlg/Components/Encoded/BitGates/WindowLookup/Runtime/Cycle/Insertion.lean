/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Parameters

/-!
# Actual native arithmetic between runtime load and same-table unlookup

Both directions read the same real source reference. The inserted native
body executes on the same complete quantum layout; the original result
measurements, recorded masks and paid parity feedback remain in order.
No table value or semantic certificate replaces the circuit syntax.
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.Insertion

noncomputable section

open Execution

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {wordWidth lowWidth highRemaining : Nat}

local notation "Model" =>
  ExecutionModel.quantum AlgorithmGate.model OracleModel.empty BitWord.model services

/-- The original literal runtime loader remains before the actual inserted body. -/
def load (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining) :
    Circuit Model ctx ctx false :=
  RuntimeTable.lookupCircuit parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack) parameters.physical parameters.sameWires parameters.height

/-- The same source reference supplies every paid parity feedback row after the inserted body. -/
def unlookup
    (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining) :
    Circuit Model ctx ctx false :=
  RuntimeUnlookup.circuit parameters.frame parameters.physical parameters.sameWires
    parameters.output parameters.mask parameters.parity parameters.temporary
    (RuntimeTable.splitInputs parameters.source)

/-- The body is physically executed between load and unlookup, without an extra allocation. -/
def circuit
    (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit Model ctx ctx false :=
  (load parameters).seq ((Circuit.unitary body).seq (unlookup parameters))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.Insertion
