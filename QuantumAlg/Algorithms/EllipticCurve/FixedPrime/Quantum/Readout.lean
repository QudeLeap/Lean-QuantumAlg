/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Corrections
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Resources

/-! # Native costs of the actual same-cell reset and measured inverse window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Boundary
open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling.Recovery
  (resetWire resetMeasurementEvent oneScopedResetPool reset_wire_pool_le)

noncomputable section

private abbrev scopedGateEvent (services : ClassicalOracleModel)
    (focus : AlgorithmGate.Coordinate) : Resource.Event (StoredWordInput.model services) :=
  Resource.Event.gate (model := StoredWordInput.model services) focus

private abbrev windowGateCount {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {allows : Bool} (focus : AlgorithmGate.Coordinate)
    (code : Circuit (StoredWordInput.model services) ctx ctx allows) (path : code.Path) : Nat :=
  ResourcePool.count (scopedGateEvent services focus) (code.resourcePool path)

private lemma reset_window_gate_le {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (focus : AlgorithmGate.Coordinate)
    (path : (actualWindowResetCode ports output services).Path) :
    windowGateCount focus (actualWindowResetCode ports output services) path ≤
      singleGateLimit active focus := by
  have bound := (ResourcePool.le_iff_count.mp (reset_window_pool_le ports output services path))
    (scopedGateEvent services focus)
  cases focus <;> simpa [singleGateLimit, oneScopedResetPool, scopedGateEvent,
    resetMeasurementEvent] using bound

private lemma reset_window_time_le {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (path : (actualWindowResetCode ports output services).Path) :
    (actualWindowResetCode ports output services).quantumTime path ≤ active := by
  have bound := Circuit.depth_le_weightedCount_of_pool_le _ Resource.Event.quantumDuration _
    path (reset_window_pool_le ports output services path)
  simpa [Circuit.quantumTime, oneScopedResetPool, ResourcePool.scale,
    resetMeasurementEvent] using bound

private lemma inverse_window_gate_le {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (services : ClassicalOracleModel)
    (focus : AlgorithmGate.Coordinate)
    (path : (liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports).Path) :
    windowGateCount focus
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports) path ≤ singleGateLimit
          (Sampling.inverseCost active ports.start) focus := by
  let inverse := inverseCode (operations := BitWord.model) (services := services) ports
  have embedded := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) inverse path
  have bound := (ResourcePool.le_iff_count.mp (inverseCode_pool_le (operations := BitWord.model)
    (services := services) ports path)) (scopedGateEvent services focus)
  rw [priorPhaseCount_complete] at bound
  apply (congrArg (ResourcePool.count (scopedGateEvent services focus)) embedded).trans_le
  cases focus <;> simpa [singleGateLimit, Sampling.inverseCost, scopedGateEvent] using bound

private lemma inverse_window_time_le {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (services : ClassicalOracleModel)
    (path : (liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports).Path) :
    (liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports).quantumTime path ≤ Sampling.inverseCost active ports.start :=
    by
  let inverse := inverseCode (operations := BitWord.model) (services := services) ports
  exact (Circuit.quantumTime_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) inverse path).trans_le
      (inverseCode_quantumTime_start_le (operations := BitWord.model) (services := services)
        ports path)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
