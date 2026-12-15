/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small.Metrics

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Preparation.Resources
import all QuantumAlg.Core.Execution.Trace

/-! # The scan continuation charges bank preparation and both option operations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

private def scanTailBudget (services : ClassicalOracleModel) (capacity scalarWidth : Nat) :
    ResourcePool (StoredWordInput.model services) :=
  ResourcePool.scale (encoding capacity).width
      (ResourcePool.singleton
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+))) +
    SmallOrder.Output.transferEnvelope (StoredWordInput.model services) (scalarWidth + 4)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (services : ClassicalOracleModel)

private lemma scan_bank_trace (path : (scanBank base capacity scalarWidth empty services).Path) :
    (scanBank base capacity scalarWidth empty services).eventTrace path =
      List.replicate (encoding capacity).width
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) := by
  change ZeroPreparation.eventTrace AlgorithmGate.model .empty
    (Factory.Prepared.layout capacity).toQuantum BitWord.model services = _
  rw [ZeroPreparation.zeroPreparation_uniform_trace AlgorithmGate.model .empty
    (Factory.Prepared.layout capacity).toQuantum 2 (fun _ => rfl) BitWord.model services]

private lemma scan_tail_pool (path : (scanTail base capacity scalarWidth empty services).Path) :
    (scanTail base capacity scalarWidth empty services).resourcePool path ≤
      scanTailBudget services capacity scalarWidth := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := scanBank base capacity scalarWidth empty services
  let lift := Factory.Prepared.transport base capacity scalarWidth rows empty
  let result := scanOutput base capacity scalarWidth
  have bound := checked_small_pool capacity scalarWidth bank lift result path
  have trace := scan_bank_trace base capacity scalarWidth empty services path.1.1.1.1
  unfold scanTailBudget
  exact bound.trans_eq (congrArg (fun pool => pool +
      SmallOrder.Output.transferEnvelope (StoredWordInput.model services) (scalarWidth + 4))
    ((congrArg ResourcePool.ofList trace).trans (ResourcePool.ofList_replicate _ _)))

/-- Neither fresh preparation nor the two paid classical instructions occupy quantum time. -/
private lemma scan_tail_time (path : (scanTail base capacity scalarWidth empty services).Path) :
    (scanTail base capacity scalarWidth empty services).quantumTime path = 0 := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := scanBank base capacity scalarWidth empty services
  let lift := Factory.Prepared.transport base capacity scalarWidth rows empty
  let result := scanOutput base capacity scalarWidth
  exact (checked_small_time capacity scalarWidth bank lift result path).trans
    (Circuit.quantumTime_prepareZero _ _ _ _ _ _)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
