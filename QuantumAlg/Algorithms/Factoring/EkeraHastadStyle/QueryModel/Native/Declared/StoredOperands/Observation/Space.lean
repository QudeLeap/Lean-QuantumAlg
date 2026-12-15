/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources

/-! # The actual observation and reset share their classical scratch capacity -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- A reset scope and an operand scope never require their scratch at the same time. -/
def reusedObservationScratch (N : Nat) : SpacePool .quantum :=
  SpacePool.max (resetSpace N) (observationScratchSpace N)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (parameter : CInputRef base (ParameterShape N))

private abbrev observedContext := Native.context base noQuantum N

private abbrev observationReadouts : Circuit (model N) (observedContext base noQuantum N)
    (observedContext base noQuantum N) :=
  Circuit.measurementSequence (gates := AlgorithmGate.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N)) (operations := BitWord.model)
    (readouts base noQuantum N)

/-- Terminal reads and packing write existing cells after the actual paid scope has exited. -/
lemma sampleBody_resident_le (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).peakResidentSpace path ≤
      observationScratchSpace N + (observedContext base noQuantum N).residentSpace := by
  let measured := observationReadouts base noQuantum N
  let written := Circuit.classical (model := model N) (allowAllocation := true)
    (BitWord.application (packing base noQuantum N))
  let prior := sampleStage base noQuantum N modulus parameter
  have observed := scopedStage_resident_le (bankWires base noQuantum N)
    (Native.liftInput base noQuantum N modulus) (Native.liftInput base noQuantum N parameter)
    path.1
  have readoutsBound : measured.peakResidentSpace path.2.1 ≤
      (observedContext base noQuantum N).residentSpace := by
    apply Circuit.peakResidentSpace_le_of_visited
    intro context present
    rw [Circuit.measurementSequence_visitedContexts] at present
    rw [(List.mem_replicate.mp present).2]
  have stored : written.peakResidentSpace path.2.2 =
      (observedContext base noQuantum N).residentSpace :=
    SpacePool.max_zero _
  have plain : (observedContext base noQuantum N).residentSpace ≤
      observationScratchSpace N + (observedContext base noQuantum N).residentSpace :=
    le_add_of_nonneg_left zero_le
  have recorded := (Circuit.peakResidentSpace_seq measured written path.2).le.trans
    (SpacePool.max_le (readoutsBound.trans plain) (stored.trans_le plain))
  exact (Circuit.peakResidentSpace_seq prior (measured.seq written) path).le.trans
    (SpacePool.max_le observed recorded)

/-- The same physical reset and next observation reuse the same scratch capacity. -/
lemma reusedCode_resident_le (path : (reusedCode base noQuantum N modulus parameter).Path) :
    (reusedCode base noQuantum N modulus parameter).peakResidentSpace path ≤
      reusedObservationScratch N + (observedContext base noQuantum N).residentSpace := by
  let reset := resetBank base noQuantum N
  let observed := sampleBody base noQuantum N modulus parameter
  have prepared := declaredReuse_reset_peakResidentSpace base noQuantum N path.1
  have sampled := sampleBody_resident_le base noQuantum N modulus parameter path.2
  have first : reset.peakResidentSpace path.1 ≤
      reusedObservationScratch N + (observedContext base noQuantum N).residentSpace :=
    prepared.trans_le (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  have later := sampled.trans
    (add_le_add (SpacePool.le_max_right (resetSpace N) (observationScratchSpace N)) le_rfl)
  exact (Circuit.peakResidentSpace_seq reset observed path).le.trans
    (SpacePool.max_le first later)

/-- Terminal reads and packing write existing cells after the actual paid scope has exited. -/
lemma sampleBody_auxiliary_le (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).peakAuxiliarySpace path ≤
      observationScratchSpace N + (observedContext base noQuantum N).auxiliarySpace := by
  let measured := observationReadouts base noQuantum N
  let written := Circuit.classical (model := model N) (allowAllocation := true)
    (BitWord.application (packing base noQuantum N))
  let prior := sampleStage base noQuantum N modulus parameter
  have observed := scopedStage_auxiliary_le (bankWires base noQuantum N)
    (Native.liftInput base noQuantum N modulus) (Native.liftInput base noQuantum N parameter)
    path.1
  have readoutsBound : measured.peakAuxiliarySpace path.2.1 ≤
      (observedContext base noQuantum N).auxiliarySpace := by
    apply Circuit.peakAuxiliarySpace_le_of_visited
    intro context present
    rw [Circuit.measurementSequence_visitedContexts] at present
    rw [(List.mem_replicate.mp present).2]
  have stored : written.peakAuxiliarySpace path.2.2 =
      (observedContext base noQuantum N).auxiliarySpace :=
    SpacePool.max_zero _
  have plain : (observedContext base noQuantum N).auxiliarySpace ≤
      observationScratchSpace N + (observedContext base noQuantum N).auxiliarySpace :=
    le_add_of_nonneg_left zero_le
  have recorded := (Circuit.peakAuxiliarySpace_seq measured written path.2).le.trans
    (SpacePool.max_le (readoutsBound.trans plain) (stored.trans_le plain))
  exact (Circuit.peakAuxiliarySpace_seq prior (measured.seq written) path).le.trans
    (SpacePool.max_le observed recorded)

/-- The same physical reset and next observation reuse the same scratch capacity. -/
lemma reusedCode_auxiliary_le (path : (reusedCode base noQuantum N modulus parameter).Path) :
    (reusedCode base noQuantum N modulus parameter).peakAuxiliarySpace path ≤
      reusedObservationScratch N + (observedContext base noQuantum N).auxiliarySpace := by
  let reset := resetBank base noQuantum N
  let observed := sampleBody base noQuantum N modulus parameter
  have prepared := declaredReuse_reset_peakAuxiliarySpace base noQuantum N path.1
  have sampled := sampleBody_auxiliary_le base noQuantum N modulus parameter path.2
  have first : reset.peakAuxiliarySpace path.1 ≤
      reusedObservationScratch N + (observedContext base noQuantum N).auxiliarySpace :=
    prepared.trans_le (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  have later := sampled.trans
    (add_le_add (SpacePool.le_max_right (resetSpace N) (observationScratchSpace N)) le_rfl)
  exact (Circuit.peakAuxiliarySpace_seq reset observed path).le.trans
    (SpacePool.max_le first later)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
