/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
public import QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-! # Independent live-space allowance of the actual retained and scoped native endpoint -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => geometry.model G

private lemma prepareBank_resident_le (path : (prepareBank geometry G).Path) :
    (prepareBank geometry G).peakResidentSpace path ≤ (bankContext geometry G).residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visit present
  rcases List.mem_cons.mp present with original | bank
  · rw [original]
    change _ ≤ ((inputContext geometry G).addOwnedLayout ⟨3⟩ geometry.layout
      (bankFresh geometry G) (bankDisjoint geometry G)).residentSpace
    rw [RuntimeCtx.residentSpace_addOwnedLayout]
    exact le_add_self
  · exact (List.mem_singleton.mp bank) ▸ le_rfl

private lemma allocateReadouts_resident_le (path : (allocateReadouts geometry G
    (capacity geometry)).Path) :
    (allocateReadouts geometry G (capacity geometry)).peakResidentSpace path ≤
      (measured geometry G).residentSpace := by
  let count := capacity geometry
  let final := samplesContext geometry G count
  let readouts := MeasurementCells.allocate (model := m) (bankContext geometry G) 2
    (measurements geometry count)
  let reset := Circuit.retain (model := m) final (scratchKey geometry G count) (.finite 2)
    (scratchFresh geometry G count)
  refine (Circuit.peakResidentSpace_seq readouts reset path).le.trans (SpacePool.max_le ?_ ?_)
  · refine (MeasurementCells.allocate_peakResidentSpace (model := m) (bankContext geometry G)
      2 (measurements geometry count) path.1).trans ?_
    change final.residentSpace ≤ (final.addRetained (scratchKey geometry G count) (.finite 2)
      (scratchFresh geometry G count)).residentSpace
    rw [RuntimeCtx.residentSpace_addRetained]
    exact le_add_self
  · exact (Circuit.peakResidentSpace_retain _ _ _ path.2).le

private lemma allocateResult_resident_le (path : (allocateResult geometry G).Path) :
    (allocateResult geometry G).peakResidentSpace path ≤
      (resultContext geometry G).residentSpace := by
  let stage := measured geometry G
  let shape := CShape.option (.unsignedWord geometry.phaseWidth)
  let prior := Circuit.id (model := m) (allowAllocation := true) stage
  let result := Circuit.retain (model := m) stage stage.canonicalFreshKey shape
    stage.canonicalFreshKey_fresh
  refine (Circuit.peakResidentSpace_seq prior result path).le.trans (SpacePool.max_le ?_ ?_)
  · change SpacePool.max stage.residentSpace 0 ≤
      (stage.addRetained stage.canonicalFreshKey shape stage.canonicalFreshKey_fresh).residentSpace
    rw [SpacePool.max_zero, RuntimeCtx.residentSpace_addRetained]
    exact le_add_self
  · exact (Circuit.peakResidentSpace_retain _ _ _ path.2).le

private lemma reserve_mono {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post) (path : code.Path)
    (ends : code.peakResidentSpace path ≤ post.residentSpace) : pre.residentSpace ≤
      post.residentSpace := (code.input_residentSpace_le_peak path).trans ends

/-- The complete original entry, retained result layout and actual scratch set the live budget. -/
public def residentBudget : SpacePool .quantum :=
  runtimeScratchSpace geometry G + (resultContext geometry G).residentSpace

/-- The actual formal run's native retained vector and all lexical peaks fit the declared budget. -/
lemma run_resident_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (run geometry G fits).code.Path) :
    (run geometry G fits).code.peakResidentSpace path ≤ residentBudget geometry G := by
  let init := prepareBank geometry G
  let allocate := allocateReadouts geometry G (capacity geometry)
  let result := allocateResult geometry G
  let scope := scopedBody geometry G fits
  have readouts := allocateReadouts_resident_le geometry G path.2.1
  have output := allocateResult_resident_le geometry G path.2.2.1
  have afterBank := reserve_mono allocate path.2.1 readouts
  have afterSamples := reserve_mono result path.2.2.1 output
  have base : (resultContext geometry G).residentSpace ≤ residentBudget geometry G := le_add_self
  refine (Circuit.peakResidentSpace_seq init (allocate.seq (result.seq scope)) path).le.trans
    (SpacePool.max_le ((prepareBank_resident_le geometry G path.1).trans
      (afterBank.trans (afterSamples.trans base))) ?_)
  refine (Circuit.peakResidentSpace_seq allocate (result.seq scope) path.2).le.trans
    (SpacePool.max_le (readouts.trans (afterSamples.trans base)) ?_)
  exact (Circuit.peakResidentSpace_seq result scope path.2.2).le.trans
    (SpacePool.max_le (output.trans base) (scopedBody_resident_le geometry G fits path.2.2.2))

/-- Independent classical bits include the caller encodings, retained samples and workspace. -/
lemma run_classicalBits_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (run geometry G fits).code.Path) :
    SpacePool.count .classicalBits ((run geometry G fits).code.peakResidentSpace path) ≤
      SpacePool.count .classicalBits (residentBudget geometry G) :=
  run_resident_le geometry G fits path .classicalBits

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
