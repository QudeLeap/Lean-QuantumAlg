/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Operations
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-! # Paid native classical operations of the complete borrowed-input run -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => geometry.model G

private lemma prepareBank_operationWork_zero (path : (prepareBank geometry G).Path) :
    operationWork (prepareBank geometry G) path = 0 := by
  apply emptyOperationWork
  intro charge present
  change charge ∈ ZeroPreparation.eventTrace
    (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1)) geometry.oracleModel geometry.layout
    BitWord.model (ClassicalFiniteGroupOracle.model G) at present
  unfold ZeroPreparation.eventTrace at present
  obtain ⟨wire, equal⟩ := List.mem_ofFn.mp present
  rw [← equal]
  rfl

private lemma allocateReadouts_operationWork_zero
    (path : (allocateReadouts geometry G (capacity geometry)).Path) :
    operationWork (allocateReadouts geometry G (capacity geometry)) path = 0 := by
  let cells := MeasurementCells.allocate (model := m) (bankContext geometry G) 2
    (measurements geometry (capacity geometry))
  have silent := MeasurementCells.allocate_eventTrace (model := m) (bankContext geometry G) 2
    (measurements geometry (capacity geometry)) path.1
  apply emptyOperationWork
  intro charge present
  change charge ∈ cells.eventTrace path.1 ++ [] at present
  rw [silent] at present
  exact (List.not_mem_nil present).elim

private lemma allocateResult_operationWork_zero (path : (allocateResult geometry G).Path) :
    operationWork (allocateResult geometry G) path = 0 := by
  have silent := RetainedCells.allocate_eventTrace (model := m) (measured geometry G)
    (resultShapes geometry) path
  apply emptyOperationWork
  intro charge present
  rw [show (allocateResult geometry G).eventTrace path = [] from silent] at present
  exact (List.not_mem_nil present).elim

/-- The charged native word work of every path fits the independent declaration. -/
lemma run_nativeOperationWork_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (run geometry G fits).code.Path) :
    operationWork (run geometry G fits).code path ≤ nativeOperationBudget geometry G := by
  let bank := prepareBank geometry G
  let readouts := allocateReadouts geometry G (capacity geometry)
  let result := allocateResult geometry G
  let body := scopedBody geometry G fits
  change operationWork (bank.seq (readouts.seq (result.seq body))) path ≤ _
  rw [operationWork_seq bank (readouts.seq (result.seq body)) path,
    operationWork_seq readouts (result.seq body) path.2,
    operationWork_seq result body path.2.2, prepareBank_operationWork_zero geometry G path.1,
    allocateReadouts_operationWork_zero geometry G path.2.1,
    allocateResult_operationWork_zero geometry G path.2.2.1]
  simpa only [Nat.zero_add] using scopedBody_operationWork_le geometry G fits path.2.2.2

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
