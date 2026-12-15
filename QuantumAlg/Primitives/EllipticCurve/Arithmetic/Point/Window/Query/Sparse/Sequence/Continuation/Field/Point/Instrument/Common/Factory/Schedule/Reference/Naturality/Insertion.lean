/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Lookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Insertion

/-! # Reference naturality of the actual load, native body and same-table unlookup

The original existing placement supplies the same stored source array to both
directions. Actual native execution stays between the full load and the full
measured unlookup, with every original outcome, hidden state and chronological
path retained [dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.Insertion

noncomputable section

open Execution

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {wordWidth lowWidth highRemaining : Nat}

/-- The literal original three-stage insertion retains arbitrary full reference coherences. -/
private lemma circuit_reference_natural
    (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    ReferenceNatural (circuit parameters body) environment := by
  unfold circuit
  refine (RuntimeTable.lookupCircuit_reference_natural parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack) parameters.physical parameters.sameWires parameters.height
        environment).seq ?_
  exact (unitary_reference_natural body environment).seq
    (RuntimeUnlookup.circuit_reference_natural parameters.frame parameters.physical
      parameters.sameWires parameters.parity parameters.temporary
      (RuntimeTable.splitInputs parameters.source) environment parameters.output parameters.mask)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.Insertion
