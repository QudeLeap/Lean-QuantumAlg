/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Pair.StoreEvent

/-! # The two actual columns share the same recorded frequency and arithmetic mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

variable {total : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {window : WindowIndex total → WindowCircuit ctx operations services}
  {R : Register} {step : WindowStepState window ((Geometry.branchRegister total).prod R)}
variable (data : PairedScheduleData window R step)
private def PairedScheduleData.terminal (good : Set (Branch total))
    (read : Store ctx → Branch total) : Prop :=
  ∀ row : BranchIndex total R, row.1 ∈ good → ∀ store,
    data.phase row [] store = readoutCoefficient total (read store) row.1

private def PairedScheduleData.fiber (good : Set (Branch total))
    {Output : Register} (evaluate : Branch total → Output.Index) : Prop :=
  ∀ left right : BranchIndex total R, left.1 ∈ good → right.1 ∈ good →
    (data.label left [] = data.label right [] ↔
      evaluate left.1 = evaluate right.1 ∧ left.2 = right.2)

variable (environment : (ExecutionModel.quantum AlgorithmGate.model .empty
    operations services).Environment) (good : Set (Branch total))
  (indices : List (WindowIndex total))
  {H : Type} [Fintype H] (record : Store ctx × (services.HiddenState × H))

private def PairedScheduleData.product :=
  @certified_fed_outcome_product total ctx operations services window environment
    (PairedReference total R) step data.domain data.outcome data.finite data.one indices

private def PairedScheduleData.frequency (read : Store ctx → Branch total)
    {Mask : Type} (masked : ChronologicalMasks data.outcome indices → Mask) : Type :=
  ∀ (state : State ctx (PairedReference total R) (services.HiddenState × H))
    (ready : windowSequenceDomain window (PairedReference total R) step data.domain indices H
      state),
    letI := chronologicalMaskFintype data.finite indices
    let actual := data.product environment indices H state ready
    RecordedFrequencyIndex (fun raw => read (actual.kernel.record record raw).1) masked

private def PairedScheduleData.phases (columns : data.columns good)
    (row : BranchIndex total R) (allowed : row.1 ∈ good) :=
  PLift.up (@actual_fed_column_phase total ctx operations services window environment
    (PairedReference total R) step data.domain data.outcome data.finite data.one (data.label row)
    (data.phase row) data.legal data.arithmetic (columns row allowed) indices)

private def PairedScheduleData.activeColumns (columns : data.columns good)
    (present : data.legal indices record.1)
    (state : State ctx (PairedReference total R) (services.HiddenState × H))
    (ready : windowSequenceDomain window (PairedReference total R) step data.domain indices H state)
    (row : BranchIndex total R) (allowed : row.1 ∈ good) :=
  let aligned := data.phases environment good indices columns row allowed
  PLift.up (fun raw => aligned.down H state ready record raw present)

/-- Move a measured column to its original basis and physical mask in one step.
The same raw outcome determines both the operator and the outgoing phase. -/
private lemma transport_mask_column {Raw Mask : Type} {R : Register}
    {entry start last : R.Index} {before : ℂ} {initial : Raw → ℂ}
    {operator : Raw → HilbertOperator R} {after : Raw → ℂ}
    (atStart : entry = start ∧ before = 1)
    (observed : ∀ raw, ColumnPhaseLaw (operator raw) start last (initial raw) before (after raw))
    {Frequency : Type} (index : Raw ≃ Frequency × Mask)
    (masked : Raw → Mask) (amplitude : Mask → ℂ)
    (weight : ∀ raw, initial raw = amplitude (masked raw))
    (same : ∀ raw, masked raw = (index raw).2) (raw : Raw) :
    ColumnPhaseLaw (operator raw) entry last (amplitude (index raw).2) 1 (after raw) := by
  rw [atStart.1, ← atStart.2, ← same raw, ← weight raw]
  exact observed raw

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
