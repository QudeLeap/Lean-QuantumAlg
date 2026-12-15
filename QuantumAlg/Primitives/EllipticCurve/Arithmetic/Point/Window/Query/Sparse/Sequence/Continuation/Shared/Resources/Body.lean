/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix

/-! # Actual resource transport for both sparse query columns -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse

noncomputable section

open EncodedBit Execution

private abbrev GatePool := ResourcePool (.quantum AlgorithmGate.model .empty)

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} (source : Inputs capacity ctx)
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)

private abbrev queryWidth := source.highRemaining + source.lowWidth

private def columnCost (occurrence : Fin 6) : GatePool :=
  let ports := QueryColumns.assignment occurrence
  if occurrence.val = 3 then
    (Native.Exceptional.program params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports)).eventCost
  else
    (Native.program params (savedEncoding params within ports)
      (enable params within ports)).eventCost

private def columnTime (occurrence : Fin 6) : Nat :=
  let ports := QueryColumns.assignment occurrence
  if occurrence.val = 3 then
    (Native.Exceptional.program params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports)).evaluatedEventDepth Resource.Event.quantumDuration
  else
    (Native.program params (savedEncoding params within ports) (enable params within ports)
      ).evaluatedEventDepth Resource.Event.quantumDuration

private lemma pointBody_cost (occurrence : Fin 6) :
    ((backend params within).pointBody occurrence).eventCost =
      columnCost params within occurrence := by
  unfold QueryColumns.Backend.pointBody columnCost
  split_ifs
  · exact UnitaryCircuit.placeAt_eventCost _ _ _ _ _
  · exact UnitaryCircuit.placeAt_eventCost _ _ _ _ _

private lemma pointBody_time (occurrence : Fin 6) :
    ((backend params within).pointBody occurrence).evaluatedEventDepth
      Resource.Event.quantumDuration = columnTime params within occurrence := by
  unfold QueryColumns.Backend.pointBody columnTime
  split_ifs
  · exact UnitaryCircuit.placeAt_evaluatedEventDepth _ _ _ _ _ _
  · exact UnitaryCircuit.placeAt_evaluatedEventDepth _ _ _ _ _ _

private lemma placePoint_cost (stream : Fin 2) (program : UnitaryCircuit AlgorithmGate.model
    .empty (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (placePoint stream program).eventCost = program.eventCost :=
  (UnitaryCircuit.placeAt_eventCost _ _ _ _ (suffixProgram capacity program)).trans
    (UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventCost (15 + extraWidth capacity) program)

private lemma placePoint_time (stream : Fin 2) (program : UnitaryCircuit AlgorithmGate.model
    .empty (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (placePoint stream program).evaluatedEventDepth Resource.Event.quantumDuration =
      program.evaluatedEventDepth Resource.Event.quantumDuration :=
  (UnitaryCircuit.placeAt_evaluatedEventDepth _ _ _ _ _
    (suffixProgram capacity program)).trans (suffixProgram_quantumTime capacity program)

/-- Equal-wire placement and both layout lifts preserve each actual native occurrence. -/
private lemma actual_query_body_cost (occurrence : Fin 6) :
    (source.body params within occurrence).eventCost =
      (Enable.program capacity source.stream (queryWidth source) source.bounded).eventCost +
        (columnCost params within occurrence +
          (Enable.inverseProgram capacity source.stream (queryWidth source) source.bounded
            ).eventCost) := by
  unfold Inputs.body nativeAt
  rw [unitaryOfEqualWires_cost]
  change ((Enable.program capacity source.stream (queryWidth source) source.bounded).seq
    ((placePoint source.stream ((backend params within).pointBody occurrence)).seq
      (Enable.inverseProgram capacity source.stream (queryWidth source) source.bounded)
    )).eventCost = _
  rw [UnitaryCircuit.seq_eventCost, UnitaryCircuit.seq_eventCost, placePoint_cost, pointBody_cost]

/-- Actual column dependencies survive both physical placements without recomputation. -/
private lemma actual_query_body_time (occurrence : Fin 6) :
    (source.body params within occurrence).evaluatedEventDepth Resource.Event.quantumDuration =
      (Enable.program capacity source.stream (queryWidth source) source.bounded
        ).evaluatedEventDepth Resource.Event.quantumDuration +
        (columnTime params within occurrence +
          (Enable.inverseProgram capacity source.stream (queryWidth source) source.bounded
            ).evaluatedEventDepth Resource.Event.quantumDuration) := by
  have same := unitaryOfEqualWires_depth _ _ source.sameWires
    (body params within source.stream (queryWidth source) source.bounded occurrence) .empty .empty
  change DepthExpr.depthEval Resource.Event.quantumDuration
    (source.body params within occurrence).eventDepth = _
  refine (congrArg (DepthExpr.depthEval Resource.Event.quantumDuration) same).trans ?_
  change ((Enable.program capacity source.stream (queryWidth source) source.bounded).seq
    ((placePoint source.stream ((backend params within).pointBody occurrence)).seq
      (Enable.inverseProgram capacity source.stream (queryWidth source) source.bounded)
    )).evaluatedEventDepth Resource.Event.quantumDuration = _
  rw [UnitaryCircuit.evaluatedEventDepth_seq, UnitaryCircuit.evaluatedEventDepth_seq,
    placePoint_time, pointBody_time]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse
