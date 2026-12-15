/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Feedback
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs

/-!
# The actual chronological capacity rounds and terminal first-factor pack

Each iteration allocates precisely its real packed draw, computed parameter
and measured phase record. The original runtime modulus and all persistent
latches are structurally lifted through those same heads. The existing
feedback combines each verified result, and one terminal instruction packs
the earlier first success.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private abbrev sampled (ctx : RuntimeCtx .quantum) (width : Nat) : RuntimeCtx .quantum :=
  ctx.addRetained ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh

private abbrev parameterized (ctx : RuntimeCtx .quantum) (width : Nat) : RuntimeCtx .quantum :=
  (sampled ctx width).addRetained (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh

/-- A completed attempt retains its real sampling, parameter and phase measurements. -/
abbrev next (ctx : RuntimeCtx .quantum) (width : Nat) : RuntimeCtx .quantum :=
  CapacityObservation.post (parameterized ctx width) width

private def sampleCell (ctx : RuntimeCtx .quantum) (width : Nat) :
    CWriteRef (parameterized ctx width) (Sampler.Capacity.SampleShape width) :=
  (CWriteRef.retainedHead ctx ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh).underRetained (sampled ctx width).canonicalFreshKey
    (ParameterShape width) (sampled ctx width).canonicalFreshKey_fresh

private def parameterCell (ctx : RuntimeCtx .quantum) (width : Nat) :
    CWriteRef (parameterized ctx width) (ParameterShape width) :=
  CWriteRef.retainedHead (sampled ctx width) (sampled ctx width).canonicalFreshKey
    (ParameterShape width) (sampled ctx width).canonicalFreshKey_fresh

private def liftSampleRead {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    CInputRef (parameterized ctx width) shape :=
  (input.underRetained ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh).underRetained (sampled ctx width).canonicalFreshKey
    (ParameterShape width) (sampled ctx width).canonicalFreshKey_fresh

private def liftSampleWrite {shape : CShape} (output : CWriteRef ctx shape) (width : Nat) :
    CWriteRef (parameterized ctx width) shape :=
  (output.underRetained ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh).underRetained (sampled ctx width).canonicalFreshKey
    (ParameterShape width) (sampled ctx width).canonicalFreshKey_fresh

private def feedbackAtSample (refs : CapacityRound.FeedbackRefs ctx width) :
    CapacityRound.FeedbackRefs (parameterized ctx width) width where
  result := liftSampleWrite refs.result width
  selector :=
    { selection :=
        { accepted := liftSampleWrite refs.selector.selection.accepted width
          selected := liftSampleWrite refs.selector.selection.selected width }
      unpacked := liftSampleWrite refs.selector.unpacked width }

/-- Re-use the same runtime modulus beneath all actual allocations of the completed attempt. -/
def nextInput {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    CInputRef (next ctx width) shape :=
  CapacityObservation.liftInput (parameterized ctx width) width (liftSampleRead input width)

/-- The next attempt inherits precisely the former persistent first-success destinations. -/
def nextFeedback (refs : CapacityRound.FeedbackRefs ctx width) :
    CapacityRound.FeedbackRefs (next ctx width) width :=
  CapacityRound.liftFeedback (feedbackAtSample refs)

private lemma sampleWires
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityQuery.layout width).wires = (parameterized ctx width).quantumLayout.wires := by
  exact wires.trans (ctx.quantumLayout_wires.trans
    (parameterized ctx width).quantumLayout_wires.symm)

private lemma nextWires
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityQuery.layout width).wires = (next ctx width).quantumLayout.wires :=
  wires.trans (ctx.quantumLayout_wires.trans
    ((CapacityObservation.post_quantumWires (parameterized ctx width) width).symm.trans
      (next ctx width).quantumLayout_wires.symm))

private abbrev sampleAllocation (ctx : RuntimeCtx .quantum) (width : Nat) :
    Circuit (CapacityQuery.model width) ctx (sampled ctx width) :=
  Circuit.retain (model := CapacityQuery.model width) ctx ctx.canonicalFreshKey
    (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh

private abbrev parameterAllocation (ctx : RuntimeCtx .quantum) (width : Nat) :
    Circuit (CapacityQuery.model width) (sampled ctx width) (parameterized ctx width) :=
  Circuit.retain (model := CapacityQuery.model width) (sampled ctx width)
    (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh

private def paidAttempt (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    Circuit (CapacityQuery.model width) (parameterized ctx width) (next ctx width) :=
  CapacityRound.attempt (liftSampleRead modulus width) (sampleCell ctx width)
    (parameterCell ctx width) (feedbackAtSample refs) (sampleWires wires)

/-- One actual draw, verified execution and first-success feedback with precisely its real heads. -/
def attempt (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    Circuit (CapacityQuery.model width) ctx (next ctx width) :=
  .seq (sampleAllocation ctx width)
    (.seq (parameterAllocation ctx width) (paidAttempt modulus refs wires))

/-- The final context is exactly the chronological sequence of real retained results. -/
def context (ctx : RuntimeCtx .quantum) (width : Nat) : Nat → RuntimeCtx .quantum
  | 0 => ctx
  | count + 1 => context (next ctx width) width count

/-- The real first-success destinations remain live at the end of every prefix. -/
def finalFeedback (count : Nat) : ∀ {localCtx : RuntimeCtx .quantum},
    CapacityRound.FeedbackRefs localCtx width →
    CapacityRound.FeedbackRefs (context localCtx width count) width :=
  match count with
  | 0 => fun refs => refs
  | count + 1 => fun refs => finalFeedback count (nextFeedback refs)

/-- Zero repetitions use identity, and each successor runs the preceding verified attempt once. -/
def body (count : Nat) : ∀ {localCtx : RuntimeCtx .quantum},
    CInputRef localCtx (.unsignedWord (width + 1)) → CapacityRound.FeedbackRefs localCtx width →
    (CapacityQuery.layout width).wires = localCtx.quantumLayout.wires →
    Circuit (CapacityQuery.model width) localCtx (context localCtx width count) :=
  match count with
  | 0 => fun _ _ _ => Circuit.id (model := CapacityQuery.model width) _
  | count + 1 => fun modulus refs wires =>
    .seq (attempt modulus refs wires)
      (body count (nextInput modulus width) (nextFeedback refs) (nextWires wires))

/-- The final paid encoder overwrites the latest-round result with the true first success. -/
def pack (count : Nat) (refs : CapacityRound.FeedbackRefs ctx width) :
    Circuit (CapacityQuery.model width) (context ctx width count) (context ctx width count) :=
  let final := finalFeedback count refs
  BitWord.instruction (execution := CapacityQuery.model width)
    (.packOption (context ctx width count)
      (.product (.storage final.selector.selection.accepted.toCStorageRef)
        (.storage final.selector.selection.selected.toCStorageRef)) final.result)

/-- Execute precisely the public number of attempts, then pack the actual persistent result. -/
def code (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) (count : Nat) :
    Circuit (CapacityQuery.model width) ctx (context ctx width count) :=
  .seq (body count modulus refs wires) (pack count refs)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
