/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.QuditShift.Reset.Circuit.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Resources

/-! # Native event counts and duration of a full physical bank reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution EncodedBit QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def oneScopedResetPool (services : ClassicalOracleModel) :
    ResourcePool (StoredWordInput.model services) :=
  ResourcePool.singleton (resetMeasurementEvent services) +
    ResourcePool.singleton
      (Resource.Event.gate (model := StoredWordInput.model services) .singleQubit)

private def reset_wire_amount {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (resetWire wire qubit output services).Path) :
    Fin (ctx.quantumLayout.wire wire).dimension :=
  -(QuditShift.resetCircuitSelected wire (QubitReadouts.outputAt _ qubit output)
    (QuditShift.qubitRealizations ctx.quantumLayout wire qubit .empty) BitWord.model services path)

private abbrev reset_shift_trace {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (amount : Fin (ctx.quantumLayout.wire wire).dimension) (services : ClassicalOracleModel) :
    List (Resource.Event (StoredWordInput.model services)) :=
  (QuditShift.qubitShiftCircuit ctx.quantumLayout wire qubit .empty amount).eventTrace
    BitWord.model services

private lemma reset_shift_trace_bound {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (amount : Fin (ctx.quantumLayout.wire wire).dimension) (services : ClassicalOracleModel) :
    ResourcePool.ofList (reset_shift_trace wire qubit amount services) ≤
      ResourcePool.singleton
      (Resource.Event.gate (model := StoredWordInput.model services) .singleQubit) := by
  let correction := QuditShift.qubitShiftCircuit ctx.quantumLayout wire qubit .empty amount
  exact (UnitaryCircuit.ofList_eventTrace_eq_eventCost correction BitWord.model services).trans_le
    (shift_pool_le (operations := BitWord.model) (services := services) wire qubit amount)

private lemma reset_measurement_prefix_bound (services : ClassicalOracleModel)
    (trace : List (Resource.Event (StoredWordInput.model services)))
    (bounded : ResourcePool.ofList trace ≤ ResourcePool.singleton
      (Resource.Event.gate (model := StoredWordInput.model services) .singleQubit)) :
    ResourcePool.ofList (resetMeasurementEvent services :: trace) ≤ oneScopedResetPool services :=
  (ResourcePool.ofList_cons (resetMeasurementEvent services) trace).trans_le
    (add_le_add_right bounded (ResourcePool.singleton (resetMeasurementEvent services)))

private lemma reset_wire_pool_eq {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (resetWire wire qubit output services).Path) :
    (resetWire wire qubit output services).resourcePool path =
      ResourcePool.ofList (resetMeasurementEvent services ::
        reset_shift_trace wire qubit (reset_wire_amount wire qubit output services path)
          services) := by
  let cell := QubitReadouts.outputAt _ qubit output
  let shifts := QuditShift.qubitRealizations ctx.quantumLayout wire qubit .empty
  let trace := reset_shift_trace wire qubit (reset_wire_amount wire qubit output services path)
    services
  have exactPool := QuditShift.resetCircuit_pool (allowAllocation := false)
    (operations := BitWord.model) (services := services) wire cell shifts path
  let measure := fun dimension : ℕ+ => Circuit.zEvent (gates := AlgorithmGate.model)
    (oracles := .empty) dimension BitWord.model services
  have event := congrArg measure qubit
  exact exactPool.trans (congrArg (fun measured => ResourcePool.ofList (measured :: trace)) event)

private lemma reset_wire_pool_le {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (resetWire wire qubit output services).Path) :
    (resetWire wire qubit output services).resourcePool path ≤ oneScopedResetPool services := by
  let amount := reset_wire_amount wire qubit output services path
  have actual := reset_wire_pool_eq wire qubit output services path
  have shift := reset_shift_trace_bound wire qubit amount services
  exact actual.trans_le
    (reset_measurement_prefix_bound services (reset_shift_trace wire qubit amount services) shift)

private lemma full_reset_pool_bound {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (fullBankReset physical same result services).Path) :
    (fullBankReset physical same result services).resourcePool path ≤
      ResourcePool.scale ctx.systemCount (oneScopedResetPool services) := by
  let wireCode := fun wire : Fin ctx.systemCount =>
    resetWire wire (fullReset_qubit physical same wire) result services
  let body := Circuit.forRange ctx.systemCount wireCode
  have embed := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) body path
  exact embed.trans_le (Circuit.forRange_pool_le ctx.systemCount wireCode
    (oneScopedResetPool services) (fun wire child =>
      reset_wire_pool_le wire (fullReset_qubit physical same wire) result services child) path)

private lemma full_reset_duration {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (fullBankReset physical same result services).Path) :
    (fullBankReset physical same result services).quantumTime path ≤ ctx.systemCount := by
  have bound := Circuit.depth_le_weightedCount_of_pool_le _ Resource.Event.quantumDuration _
    path (full_reset_pool_bound physical same result services path)
  simpa [Circuit.quantumTime, oneScopedResetPool, ResourcePool.scale,
    resetMeasurementEvent] using bound

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
