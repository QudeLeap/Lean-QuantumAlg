/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Parameters
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Query.Placement

/-!
# Existing quantum query placement without a supplied table value

The source array is supplied by the actual enclosing table scope. Every
remaining field describes original physical systems, real classical
outcome/parity storage or a native tree height, with no semantic or cost
certificate replacing a circuit.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer

open Execution EncodedBit EncodedBit.WindowLookup

variable {Data : Type} (encoding : BinaryLabelEncoding Data)

namespace QueryPlacement

variable {encoding} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat}
  (placement : QueryPlacement encoding ctx wordWidth lowWidth highRemaining)

noncomputable section

variable {services : ClassicalOracleModel}

/-- Existing allocation-free physical code embedded identically into an enclosing lexical scope. -/
def circuit (source : CInputRef ctx
    (.fixedVector (2 ^ (highRemaining + lowWidth + 1)) (.unsignedWord wordWidth))) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx :=
  .embed (ContextEmbedding.identity ctx) ((placement.parameters source).circuit)

end

end QueryPlacement

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer
