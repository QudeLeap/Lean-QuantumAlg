/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Reset
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Layout.Quantum
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Basic
import all QuantumAlg.Core.Base.State.Normalized

/-! # Actual DATA of the sparse complete returned-matrix family. -/

namespace QuantumAlg.EncodedBit.WindowLookup
open Execution
noncomputable section

def encodedReferenceVector {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires) (state : Data)
    {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  (NormalizedVector.ket (R := ctx.register.prod Reference)
    (measuredEncodedBasis physical same state, reference)).vec

end
end QuantumAlg.EncodedBit.WindowLookup
