/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.RuntimeRow
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Selector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Reset
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Unlookup.Circuit

/-! # Reference naturality of the complete actual runtime-table unlookup

The actual measured reset precedes both stored-table parity traversals and the
native unary inverse. Every original measurement outcome, overwritten Store
fiber, chronological callback path and external coherence remains present
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeUnlookup

noncomputable section

open Execution

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}

variable (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (measured : CInputRef ctx (.bits resultWidth))
  (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)

/-- Every actual high leaf consumes the same paid runtime row and real stored phase. -/
private lemma halfCircuit_reference_natural
    (table : Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
      CInputRef ctx (.unsignedWord resultWidth))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    ReferenceNatural
      (halfCircuit frame physical sameWires measured parity temporary table) environment := by
  unfold halfCircuit
  apply SelectorFrame.circuit_reference_natural
  intro label
  exact RuntimeRow.rowCircuit_reference_natural physical sameWires measured parity temporary
    (table label) frame.lowWord frame.low.targetDistinct
    (frame.high.stack ⟨highRemaining, by omega⟩) (frame.highStack_lowWord _) lowWidth environment

variable (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
  CInputRef ctx (.unsignedWord resultWidth))
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
    services).Environment)

/-- The two original top flips surround both complete chronological runtime-table traversals. -/
private lemma phaseCircuit_reference_natural :
    ReferenceNatural
      (phaseCircuit frame physical sameWires measured parity temporary table) environment := by
  unfold phaseCircuit
  refine (unitary_reference_natural
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)) environment).seq ?_
  refine (halfCircuit_reference_natural frame physical sameWires measured parity temporary
    (table false) environment).seq ?_
  exact (unitary_reference_natural
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)) environment).seq
    (halfCircuit_reference_natural frame physical sameWires measured parity temporary
      (table true) environment)

/-- The real unary preparation and native inverse retain the same complete feedback records. -/
private lemma restorationCircuit_reference_natural :
    ReferenceNatural
      (restorationCircuit frame physical sameWires measured parity temporary table)
      environment := by
  unfold restorationCircuit
  refine (unitary_reference_natural
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (frame.low.program physical .empty)) environment).seq ?_
  exact (phaseCircuit_reference_natural frame physical sameWires measured parity temporary
    table environment).seq
      (unitary_reference_natural
        (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          (frame.low.uncomputeProgram physical)) environment)

/-- The original full unlookup consumes its real measured mask, table reads and unary inverse. -/
private lemma circuit_reference_natural
    (output : Fin resultWidth → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits resultWidth)) :
    ReferenceNatural
      (circuit frame physical sameWires output mask parity temporary table) environment := by
  unfold circuit
  exact (measuredResetWordCircuit_reference_natural physical sameWires frame.result
    frame.resultDistinct output mask environment).seq
      (restorationCircuit_reference_natural frame physical sameWires
        (.storage mask.toCStorageRef) parity temporary table environment)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeUnlookup
