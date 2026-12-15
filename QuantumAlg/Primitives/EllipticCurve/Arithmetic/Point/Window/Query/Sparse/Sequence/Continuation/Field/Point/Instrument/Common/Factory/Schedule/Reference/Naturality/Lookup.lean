/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup

/-! # Reference naturality of the actual stored-table lookup

The actual selected word uses the original stored table and keeps its
complete chronological path. The local native matrix and the recorded
Store map commute with arbitrary external-reference action
[dW19, qcnotes.tex:5381,5405,5409].
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

noncomputable section

open Execution

attribute [local instance] Classical.decEq

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width wordWidth : Nat}

/-- Every actual stored-table value keeps its exact lookup path and reference covariance. -/
private lemma lookupCircuit_reference_natural
    (source : CInputRef ctx
      (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ReferenceNatural (lookupCircuit source frame target physical sameWires height) environment := by
  intro Reference operator History _ state
  rw [lookupCircuit_execute, lookupCircuit_execute]
  refine (congrArg (fun current : State ctx Reference (services.HiddenState × History) =>
    current.mapClassical (fun entry =>
      let result := lookupCircuit_record (oracles := oracles) (services := services)
        source frame target physical sameWires height entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (ExecutionState.local_reference_unitary state
      (fun entry => (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (splitLookupProgram frame physical oracles target (tableValue (entry.1.read source))
          height)).matrix environment.quantum) operator)).trans ?_
  exact classical_unitary _ _ _

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
