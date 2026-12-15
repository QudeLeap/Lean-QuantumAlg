/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Completion
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation

/-!
# Paid first-success feedback on an actual completed capacity round

The ordinary optional selector consumes the same verified factor returned by
the measured round. Its fixed arms preserve an earlier first success.
All original cells and the restored bank remain live.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The original first-success destinations and a real slot for this round's verified factor. -/
structure FeedbackRefs (ctx : RuntimeCtx .quantum) (width : Nat) where
  result : CWriteRef ctx (.option (.unsignedWord width))
  selector : FirstAccepted.Direct.Optional.Refs ctx width

/-- Both allocations of phase readouts leave the same actual feedback cells usable. -/
def liftFeedback (refs : FeedbackRefs ctx width) :
    FeedbackRefs (CapacityObservation.post ctx width) width where
  result := CapacityObservation.liftWrite ctx width refs.result
  selector :=
    { selection :=
        { accepted := CapacityObservation.liftWrite ctx width refs.selector.selection.accepted
          selected := CapacityObservation.liftWrite ctx width refs.selector.selection.selected }
      unpacked := CapacityObservation.liftWrite ctx width refs.selector.unpacked }

/-- The real optional verifier output controls only the actual fixed native feedback branches. -/
def feedback (refs : FeedbackRefs ctx width) : Circuit (CapacityQuery.model width)
    (CapacityObservation.post ctx width) (CapacityObservation.post ctx width) :=
  FirstAccepted.Direct.Optional.into
    (.storage (liftFeedback refs).result.toCStorageRef) (liftFeedback refs).selector

/-- One physically completed attempt updates the first-success latch by the paid program. -/
def attempt (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    Circuit (CapacityQuery.model width) ctx (CapacityObservation.post ctx width) :=
  .seq (complete modulus sample parameter refs.result wires) (feedback refs)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
