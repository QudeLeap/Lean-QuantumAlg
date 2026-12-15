/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Classical.Retained.Bounds
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace

/-! # Exact classical transfer and frame accounting after either bank allocation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

section Allocations

variable {model : ExecutionModel} {a b c d e : RuntimeCtx model.kind}

private def quietExtension (code : Circuit model a b) : Prop :=
  (∀ path, code.eventTrace path = []) ∧
    (∀ path, code.quantumTime path = 0) ∧ fitsReturnedFrame code

private lemma result_allocation_quiet (initial : RuntimeCtx model.kind) (count : Nat) :
    quietExtension (MeasurementCells.allocate (model := model) initial 2 count) :=
  ⟨MeasurementCells.allocate_eventTrace (model := model) initial 2 count,
    MeasurementCells.allocate_depth (model := model) initial 2 count Resource.Event.quantumDuration,
    fun path => ⟨MeasurementCells.allocate_peakResidentSpace (model := model) initial 2 count path,
      MeasurementCells.allocate_peakAuxiliarySpace (model := model) initial 2 count path⟩⟩

private lemma checker_allocation_quiet (initial : RuntimeCtx model.kind) (shapes : List CShape) :
    quietExtension (RetainedCells.allocate (model := model) initial shapes) :=
  ⟨RetainedCells.allocate_eventTrace (model := model) initial shapes,
    RetainedCells.allocate_depth (model := model) initial shapes Resource.Event.quantumDuration,
    fun path => ⟨RetainedCells.allocate_peakResidentSpace (model := model) initial shapes path,
      RetainedCells.allocate_peakAuxiliarySpace (model := model) initial shapes path⟩⟩

private lemma output_allocation_quiet (initial : RuntimeCtx model.kind) (shape : CShape) :
    quietExtension (Circuit.retain (model := model) initial initial.canonicalFreshKey shape
      initial.canonicalFreshKey_fresh) :=
  ⟨fun _ => rfl, fun _ => rfl, fun path =>
    ⟨(Circuit.peakResidentSpace_retain (model := model) (ctx := initial)
      initial.canonicalFreshKey shape initial.canonicalFreshKey_fresh path).le,
      (Circuit.peakAuxiliarySpace_retain (model := model) (ctx := initial)
        initial.canonicalFreshKey shape initial.canonicalFreshKey_fresh path).le⟩⟩

private def preservesUsage (bank : Circuit model a b) (code : Circuit model a c)
    (origin : code.Path → bank.Path) : Prop :=
  (∀ path, code.eventTrace path = bank.eventTrace (origin path)) ∧
    (∀ path, code.quantumTime path = bank.quantumTime (origin path)) ∧
      (fitsReturnedFrame bank → fitsReturnedFrame code)

private lemma preservesUsage.extend {bank : Circuit model a b} {code : Circuit model a c}
    {origin : code.Path → bank.Path} {extension : Circuit model c d}
    (prior : preservesUsage bank code origin) (fresh : quietExtension extension) :
    preservesUsage bank (code.seq extension) (fun path => origin path.1) := by
  refine ⟨?_, ?_, fun fits => (prior.2.2 fits).seq fresh.2.2⟩
  · intro path
    change code.eventTrace path.1 ++ extension.eventTrace path.2 = _
    rw [fresh.1, List.append_nil, prior.1]
  · intro path
    exact (Circuit.quantumTime_seq code extension path.1 path.2).trans
      ((congrArg₂ Nat.add (prior.2.1 path.1) (fresh.2.1 path.2)).trans (Nat.add_zero _))

private lemma sequence_after_reservations (bank : Circuit model a b)
    {reserve : Circuit model b c} {checks : Circuit model c d} {final : Circuit model d e}
    (results : quietExtension reserve) (workspace : quietExtension checks)
    (answer : quietExtension final) :
    preservesUsage bank (((bank.seq reserve).seq checks).seq final)
      (fun path => path.1.1.1) := by
  have start : preservesUsage bank bank id := ⟨fun _ => rfl, fun _ => rfl, id⟩
  exact ((start.extend results).extend workspace).extend answer

private lemma preservesUsage.pool {bank : Circuit model a b} {code : Circuit model a c}
    {origin : code.Path → bank.Path} (same : preservesUsage bank code origin)
    (copy : Circuit model c c) (path : (code.seq copy).Path) :
    (code.seq copy).resourcePool path =
      bank.resourcePool (origin path.1) + copy.resourcePool path.2 := by
  change ResourcePool.ofList (code.eventTrace path.1 ++ copy.eventTrace path.2) = _
  rw [same.1, ResourcePool.ofList_append]
  rfl

private lemma preservesUsage.time {bank : Circuit model a b} {code : Circuit model a c}
    {origin : code.Path → bank.Path} (same : preservesUsage bank code origin)
    (copy : Circuit model c c) (path : (code.seq copy).Path)
    (zero : copy.quantumTime path.2 = 0) :
    (code.seq copy).quantumTime path = bank.quantumTime (origin path.1) :=
  (Circuit.quantumTime_seq code copy path.1 path.2).trans
    ((congrArg₂ Nat.add (same.2.1 path.1) zero).trans (Nat.add_zero _))

end Allocations

variable {before prepared : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (w scalarWidth : Nat)
  (bank : Circuit (StoredWordInput.model services) before prepared)
  (transport : ClassicalWorkspace.Transport before prepared)
  (answer : CInputRef before (retryOutputShape scalarWidth))

private abbrev scanAfterAllocation :=
  let live := retainedAttempts prepared w scalarWidth
  let kept := MeasurementCells.liftInput 2 (transport.liftInput answer)
    (2 * (scalarWidth + 4) + 1)
  let checks := verificationTransport (retainedResults prepared scalarWidth) w scalarWidth
  let saved := checks.liftInput kept
  saved.underRetained live.canonicalFreshKey (retryOutputShape scalarWidth)
    live.canonicalFreshKey_fresh

private lemma checked_small_pool (path : (checkedSmallTail w scalarWidth bank transport
    answer).Path) :
    (checkedSmallTail w scalarWidth bank transport answer).resourcePool path ≤
      bank.resourcePool path.1.1.1.1 +
        SmallOrder.Output.transferEnvelope (StoredWordInput.model services) (scalarWidth + 4) := by
  let initial := retainedResults prepared scalarWidth
  let live := retainedAttempts prepared w scalarWidth
  let output := retryOutputShape scalarWidth
  let read := scanAfterAllocation w scalarWidth transport answer
  let out := retryOutputRef live scalarWidth
  let copy := SmallOrder.Output.transfer (model := StoredWordInput.model services) read out
  have accounting := sequence_after_reservations bank
    (result_allocation_quiet (model := StoredWordInput.model services)
      prepared (2 * (scalarWidth + 4) + 1))
    (checker_allocation_quiet (model := StoredWordInput.model services)
      initial (verificationShapes w scalarWidth))
    (output_allocation_quiet (model := StoredWordInput.model services) live output)
  exact (accounting.pool copy path).le.trans (ResourcePool.add_mono le_rfl
    (SmallOrder.Output.transfer_pool (model := StoredWordInput.model services) read out path.2))

private lemma checked_small_time (path : (checkedSmallTail w scalarWidth bank transport
    answer).Path) :
    (checkedSmallTail w scalarWidth bank transport answer).quantumTime path =
      bank.quantumTime path.1.1.1.1 := by
  let initial := retainedResults prepared scalarWidth
  let live := retainedAttempts prepared w scalarWidth
  let output := retryOutputShape scalarWidth
  let read := scanAfterAllocation w scalarWidth transport answer
  let out := retryOutputRef live scalarWidth
  let copy := SmallOrder.Output.transfer (model := StoredWordInput.model services) read out
  have accounting := sequence_after_reservations bank
    (result_allocation_quiet (model := StoredWordInput.model services)
      prepared (2 * (scalarWidth + 4) + 1))
    (checker_allocation_quiet (model := StoredWordInput.model services)
      initial (verificationShapes w scalarWidth))
    (output_allocation_quiet (model := StoredWordInput.model services) live output)
  have zero : copy.quantumTime path.2 = 0 := Nat.eq_zero_of_le_zero
    (SmallOrder.Output.transfer_depth (model := StoredWordInput.model services)
      read out Resource.Event.quantumDuration path.2)
  exact accounting.time copy path zero

/-- Every path uses at most the returned frame together with a fixed amount of scratch. -/
private def fitsWithScratch {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (run : Circuit model pre post) (scratch : SpacePool model.kind) : Prop :=
  ∀ path, run.peakResidentSpace path ≤ scratch + post.residentSpace ∧
    run.peakAuxiliarySpace path ≤ scratch + post.auxiliarySpace

private lemma transfer_after_allocation {ctx : RuntimeCtx .quantum} {width : Nat}
    {setup : Circuit (StoredWordInput.model services) before ctx}
    (input : CInputRef ctx (.option (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (fit : fitsReturnedFrame setup) :
    fitsWithScratch (setup.seq (SmallOrder.Output.transfer input output))
      (SmallOrder.Output.transferSpace .quantum width) := by
  intro path
  let copy := SmallOrder.Output.transfer (model := StoredWordInput.model services) input output
  have bounds := sequence_space_after_allocations fit copy path
  exact ⟨bounds.1.trans (SmallOrder.Output.transfer_resident
      (model := StoredWordInput.model services) input output path.2),
    bounds.2.trans (SmallOrder.Output.transfer_auxiliary
      (model := StoredWordInput.model services) input output path.2)⟩

private lemma checked_small_space (fit : fitsReturnedFrame bank) :
    fitsWithScratch (checkedSmallTail w scalarWidth bank transport answer)
      (SmallOrder.Output.transferSpace .quantum (scalarWidth + 4)) := by
  let initial := retainedResults prepared scalarWidth
  let live := retainedAttempts prepared w scalarWidth
  let output := retryOutputShape scalarWidth
  let read := scanAfterAllocation w scalarWidth transport answer
  let out := retryOutputRef live scalarWidth
  have accounting := sequence_after_reservations bank
    (result_allocation_quiet (model := StoredWordInput.model services)
      prepared (2 * (scalarWidth + 4) + 1))
    (checker_allocation_quiet (model := StoredWordInput.model services)
      initial (verificationShapes w scalarWidth))
    (output_allocation_quiet (model := StoredWordInput.model services) live output)
  exact transfer_after_allocation read out (accounting.2.2 fit)


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
