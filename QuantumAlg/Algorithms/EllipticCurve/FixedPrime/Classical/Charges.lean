/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Corrections
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Loader
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Events
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources.Cardinality
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Core.Base.Accounting.Weighted.Cardinality
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame.Coordinates
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # Classical work at preparation, steady-state reload, checking and output -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Factory Sampling Sampling.Recovery Boundary
open Circuit.PathMetric
open CandidateCheck.Native.Nearest (stored_checker_pool_le)

abbrev WorkWithin {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post) (budget : Nat) :=
  ∀ path, classicalWork.charge code path ≤ budget

lemma work_of_pool {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {code : Circuit model pre post} {path : code.Path} {pool : ResourcePool model}
    {limit : Nat} (bounded : code.resourcePool path ≤ pool) (card : pool.card ≤ limit) :
    classicalWork.charge code path ≤ limit :=
  (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight bounded).trans
    ((ResourcePool.classical_weight_le_card _).trans card)

lemma loader_work (services : ClassicalOracleModel) (copies gates : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (loaderEventPool services copies gates) = copies := by
  simp [loaderEventPool, loaderCopyEvent, loaderXEvent, Resource.Event.classicalOperationWeight]

lemma full_reset_work {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    WorkWithin (fullBankReset physical same result services) 0 := by
  intro path
  have bounded := full_reset_pool_bound physical same result services path
  refine (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight bounded).trans ?_
  simp [ResourcePool.scale, oneScopedResetPool, resetMeasurementEvent,
    Resource.Event.classicalOperationWeight]

lemma prepended_load_work (services : ClassicalOracleModel)
    (count copies gates : Nat) (load : List (Resource.Event (StoredWordInput.model services)))
    (pool : ResourcePool.ofList load = loaderEventPool services copies gates) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (ResourcePool.ofList (
        List.replicate count (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) ++
          load)) ≤ copies := by
  rw [ResourcePool.ofList_append, pool, ResourcePool.weightedCount_add, loader_work]
  simp [ResourcePool.ofList_replicate, ResourcePool.scale,
    Resource.Event.classicalOperationWeight]

lemma prepare_and_load_work (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) :
    WorkWithin (Factory.Prepared.prepareAndLoad base width scalarWidth
      baseCount empty services) (width + width) := by
  intro path
  have split := Factory.Prepared.prepareAndLoad_events base width
    scalarWidth baseCount empty services path
  obtain ⟨selected, _, pool⟩ := Factory.Prepared.loader_resourcePool
    base width scalarWidth baseCount empty services path.2
  exact (congrArg (fun trace : List (Resource.Event (StoredWordInput.model services)) =>
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (ResourcePool.ofList trace)) split).trans_le
    (prepended_load_work services (encoding width).width
      (width + width) selected _ pool)

lemma result_cell_work {ctx : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (dimension : ℕ+) (count : Nat) :
    WorkWithin (MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count) 0 := by
  intro path
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList ((MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count).eventTrace path)) ≤ 0
  rw [MeasurementCells.allocate_eventTrace, ResourcePool.ofList_nil,
    ResourcePool.weightedCount_zero]

lemma work_seq {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid) (second : Circuit model mid post) {left right : Nat}
    (a : WorkWithin first left) (b : WorkWithin second right) :
    WorkWithin (first.seq second) (left + right) :=
  fun path => (classicalWork.serial first second path).le.trans
    (Nat.add_le_add (a path.1) (b path.2))

lemma work_of_envelope {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {code : Circuit model pre post} {limit : Nat} {pool : ResourcePool model}
    (card : pool.card ≤ limit) (bounded : ∀ path, code.resourcePool path ≤ pool) :
    WorkWithin code limit :=
  fun path => work_of_pool (code := code) (path := path) (bounded path) card

open QuantumFourierTransform.Semiclassical.Window (BitPosition)

def checkingPool (services : ClassicalOracleModel) (width scalar : Nat) :=
  CandidateCheck.Native.Nearest.storedCheckerEnvelope (StoredWordInput.model services)
    width scalar

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel)

lemma opening_pool {ctx : RuntimeCtx .quantum} {w scalar : Nat}
    (borrow : CInputRef ctx (Input.shape w scalar))
    (bits : BitPosition (scalar + 4) → CWriteRef ctx (.finite 2))
    (path : (completeVerification services borrow bits).Path) :
    (completeVerification services borrow bits).resourcePool path ≤
      checkingPool services w scalar :=
  stored_checker_pool_le (width := w) (capacity := scalar) _ _ _ _ _ _ _ path

lemma retry_pool {w scalar : Nat}
    (source : CInputRef base (Input.shape w scalar))
    (path : (retryVerify base w scalar empty services source).Path) :
    (retryVerify base w scalar empty services source).resourcePool path ≤
      checkingPool services w scalar := by
  unfold retryVerify
  exact stored_checker_pool_le (width := w) (capacity := scalar) _ _ _ _ _ _ _ path

lemma terminal_pack_work {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat}
    (ports : Sampling.VerificationPorts ctx width scalarWidth) :
    WorkWithin (packCheckedOutput services ports) 1 := by
  intro path
  obtain ⟨coordinate, trace⟩ := pack_checked_trace services ports path
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList ((packCheckedOutput services ports).eventTrace path)) ≤ _
  rw [trace]
  exact le_rfl

lemma copied_work {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (load : Circuit (StoredWordInput.model services) ctx ctx) (count : Nat)
    (copies : ∀ path, ∃ used ≤ count,
      load.resourcePool path = loaderEventPool services count used) :
    WorkWithin load count := by
  intro path
  obtain ⟨selected, _, pool⟩ := copies path
  exact (congrArg (ResourcePool.weightedCount Resource.Event.classicalOperationWeight)
    pool).trans_le (loader_work services count selected).le

def drawCost (width scalarWidth : Nat) :=
  OffsetPoint.Runtime.drawCost width scalarWidth

lemma draw_work {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat}
    (services : ClassicalOracleModel) (input : CInputRef ctx (Input.shape width scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape width)) :
    WorkWithin (OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw)
      (drawCost width scalarWidth) :=
  work_of_envelope (code := OffsetPoint.Runtime.into (model := StoredWordInput.model services)
    input raw) (pool := OffsetPoint.Runtime.envelope (StoredWordInput.model services)
    width scalarWidth)
    (OffsetPoint.Runtime.envelope_card_le (StoredWordInput.model services) width scalarWidth)
    (OffsetPoint.Runtime.into_pool_le (model := StoredWordInput.model services) input raw)

section Restart

variable {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat} (bank : OwnedBank ctx)
  (physical : QubitLayout (encoding width).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (width + width) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Initialization.word width).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape width scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape width)) (result : CWriteRef ctx (.finite 2))
  (services : ClassicalOracleModel)

lemma load_work :
    WorkWithin (Initialization.Stored.code bank physical
      positions placement (restartX raw) (restartY raw) services) (width + width) :=
  copied_work (services := services) _ (width + width)
    (Gate.ClassicalMask.WordPair.code_resourcePool bank physical
      (Initialization.word width) positions placement
      (restartX raw) (restartY raw) services)

lemma restart_work :
    WorkWithin (restartSameBank bank physical same positions placement input raw result services)
      (drawCost width scalarWidth + (0 + (width + width))) := by
  unfold restartSameBank
  exact work_seq _ _ (draw_work services input raw)
    (work_seq _ _ (full_reset_work physical same result services)
      (load_work bank physical positions placement raw services))

end Restart

lemma decision_work {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width scalar : Nat}
    (count : Nat) (record : CInputRef ctx (Input.shape width scalar)) (limit : Nat)
    (card : (SmallOrder.Preparation.envelope model width scalar count).card ≤ limit) :
    WorkWithin (SmallOrder.Preparation.code (model := model) count record) limit :=
  work_of_envelope (code := SmallOrder.Preparation.code (model := model) count record)
    card (SmallOrder.Preparation.code_pool_le (model := model) count record)

variable {w s : Nat} (input : CInputRef base (Input.shape w s))

lemma retry_load_work :
    WorkWithin (retryLoad base w s empty services input)
      (drawCost w s + (0 + (w + w))) := by
  let bank := retryOwnedBank base w s empty
  let physical := Factory.Prepared.layout w
  let bankEq := (retryOwnedBank_layout base w s empty).symm
  exact restart_work bank physical (retryPhysicalWires base w s empty)
    (@retry_load_positions _ w bank physical bankEq)
    (@retry_load_placement _ w bank physical bankEq)
    (retryBorrowedInput base w s empty input) (retryRawWrite base w s empty)
    (retryResetResult base w s empty) services

attribute [local irreducible] checkingPool

lemma initial_checker_work {limit : Nat}
    (card : (checkingPool services w s).card ≤ limit) :
    WorkWithin (scopedFirstVerifier base w s empty services input) limit := by
  let borrow := originalRetainedRead base w s empty input
  let bits := roundResults base w s empty
  let reserve := verificationAllocation (ctx := FirstBank base w s empty)
    (w := w) (scalarWidth := s) services
  let verify := completeVerification services borrow bits
  have fresh : WorkWithin reserve 0 := by
    intro path
    have pool : reserve.resourcePool path = 0 := verification_alloc_pool_empty services path
    exact ((congrArg (ResourcePool.weightedCount Resource.Event.classicalOperationWeight)
      pool).trans (ResourcePool.weightedCount_zero _)).le
  have done : WorkWithin verify limit :=
    work_of_envelope (code := verify) (pool := checkingPool services w s)
      card
      (opening_pool services borrow bits)
  have both := work_seq reserve verify fresh done
  rw [Nat.zero_add] at both
  exact both

lemma retry_checker_work {limit : Nat}
    (card : (checkingPool services w s).card ≤ limit) :
    WorkWithin (retryVerify base w s empty services input) limit := by
  exact work_of_envelope (code := retryVerify base w s empty services input)
    (pool := checkingPool services w s) card
    (retry_pool base empty services input)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
