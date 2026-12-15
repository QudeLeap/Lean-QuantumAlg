/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row

/-! # Reference naturality of actual runtime row feedback

The original complete execution equation retains every paid parity write and
the physical phase selected by the resulting Store. Its full local operator
commutes with the arbitrary external-reference action, and the original record
map keeps every overwritten fiber and chronological path
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeRow

noncomputable section

open Execution

attribute [local instance] Classical.decEq

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {wordWidth columns : Nat}

/-- Actual full-width parity and its stored-vector physical phase retain reference covariance. -/
private lemma rowCircuit_reference_natural (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (target : Word encoding columns)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (selector : EncodedBit encoding)
    (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ReferenceNatural
      (rowCircuit physical sameWires measured parity temporary table target distinct
        selector outside height) environment := by
  intro Reference operator History _ state
  rw [rowCircuit_execute, rowCircuit_execute]
  refine (congrArg (fun current : State ctx Reference (services.HiddenState × History) =>
    current.mapClassical (fun entry =>
      let result := rowCircuitRecord (oracles := oracles) (services := services)
        physical sameWires measured parity temporary table target distinct selector outside
          height entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (ExecutionState.local_reference_unitary state
      (fun entry =>
        (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          (wordMaskParityPhaseProgram physical oracles target distinct selector outside
            (MaskParity.storedConstant ((rowRecord (oracles := oracles) (services := services)
              measured parity temporary table (List.ofFn fun index : Fin columns => index)
                entry.1).1.read (MaskParity.rowInput parity))) height)).matrix
          environment.quantum) operator)).trans ?_
  exact classical_unitary _ _ _

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeRow
