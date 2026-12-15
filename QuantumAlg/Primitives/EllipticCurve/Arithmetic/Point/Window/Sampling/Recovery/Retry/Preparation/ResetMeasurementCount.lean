/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.QubitReadouts
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # Exact Z-measurement count of the existing full-bank reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution EncodedBit

noncomputable section

private abbrev resetMeasurementEvent (services : ClassicalOracleModel) :
    Resource.Event (StoredWordInput.model services) :=
  .measurement (2 : ℕ+)

private abbrev resetMeasurements {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum} {allows : Bool}
    (code : Circuit (StoredWordInput.model services) before after allows) (path : code.Path) :
    Nat := ResourcePool.count (resetMeasurementEvent services) (code.resourcePool path)

private abbrev resetWire {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) ctx ctx false :=
  QuditShift.resetCircuit wire (QubitReadouts.outputAt _ qubit output)
    (QuditShift.qubitRealizations _ _ qubit .empty) BitWord.model services false

private lemma resetWire_measurements {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (resetWire wire qubit output services).Path) :
    resetMeasurements (resetWire wire qubit output services) path = 1 := by
  let cell := QubitReadouts.outputAt _ qubit output
  let shifts := QuditShift.qubitRealizations ctx.quantumLayout wire qubit .empty
  let selected := QuditShift.resetCircuitSelected wire cell shifts BitWord.model services path
  change ResourcePool.count (resetMeasurementEvent services)
    (ResourcePool.ofList ((QuditShift.resetCircuit wire cell shifts
      BitWord.model services false).eventTrace path)) = 1
  rw [QuditShift.resetCircuit_eventTrace]
  change ResourcePool.count (resetMeasurementEvent services)
    (ResourcePool.ofList (Circuit.zEvent (ctx.quantumLayout.wire wire).dimension
      BitWord.model services ::
        (QuditShift.qubitShiftCircuit ctx.quantumLayout wire qubit .empty
          (-selected)).eventTrace BitWord.model services)) = 1
  have event := congrArg
    (fun dimension : ℕ+ => Circuit.zEvent (gates := AlgorithmGate.model)
      (oracles := .empty) dimension BitWord.model services) qubit
  rw [event, QuditShift.qubitShiftCircuit_events ctx.quantumLayout wire
    qubit .empty (-selected) BitWord.model services]
  split_ifs <;> simp [resetMeasurementEvent, Circuit.zEvent]

/-- Each path measures every physical wire of the same original bank exactly once. -/
private lemma fullBankReset_measurement_count {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    let code := fullBankReset physical same result services
    ∀ path : code.Path, resetMeasurements code path = ctx.systemCount := by
  intro code path
  let wireCode := fun wire : Fin ctx.systemCount =>
    resetWire wire (fullReset_qubit physical same wire) result services
  let body := Circuit.forRange ctx.systemCount wireCode
  have embed := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) body path
  have tally := Circuit.forRange_event_count (resetMeasurementEvent services) ctx.systemCount
    wireCode 1 (fun wire child =>
      resetWire_measurements wire (fullReset_qubit physical same wire) result services child) path
  exact (congrArg (ResourcePool.count (resetMeasurementEvent services)) embed).trans
    (tally.trans (Nat.mul_one _))

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
