/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size.Bound
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Static size of the actual borrowed-input endpoint and all stored branches -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

noncomputable section

open Execution ClassicalWorkspace RetryController
open ClassicalRoutines ClassicalRoutines.FiniteCyclicDLP

private lemma retained_cells_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (shapes : List CShape) :
    (RetainedCells.allocate (model := model) ctx shapes).size = 1 + 2 * shapes.length := by
  induction shapes with
  | nil => rfl
  | cons head tail ih =>
      simp only [RetainedCells.allocate, Circuit.circuit_seq_size, Circuit.circuit_retain_size,
        List.length_cons, ih]
      omega

private lemma measurement_cells_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (count : Nat) :
    (MeasurementCells.allocate (model := model) ctx 2 count).size = 1 + 2 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [MeasurementCells.allocate, Circuit.circuit_seq_size, Circuit.circuit_retain_size,
        ih]
      omega

private lemma trivial_branch_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (Trivial.Native.zeroInto (model := model) output).size = 5 := by
  unfold Trivial.Native.zeroInto
  change (ClassicalWorkspace.withCells ctx (Trivial.Native.zeroShapes width) _).size = 2 + 3
  exact withCells_size ctx (Trivial.Native.zeroShapes width) _ 3 (by intros; rfl)

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma allocated_readouts_size :
    (allocateReadouts geometry G (capacity geometry)).size =
      3 + 2 * measurements geometry (capacity geometry) := by
  unfold allocateReadouts
  change 1 + (MeasurementCells.allocate (model := geometry.model G) (bankContext geometry G)
    2 (measurements geometry (capacity geometry))).size + 1 = _
  rw [measurement_cells_size]
  omega

private lemma paid_order_branch_size {ctx : RuntimeCtx .quantum}
    (inputs : Inputs geometry G ctx)
    (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1)))
    (trivial : CWriteRef ctx .bit)
    (output : CWriteRef ctx (.option (.unsignedWord geometry.phaseWidth)))
    (nontrivial : Circuit (geometry.model G) ctx ctx) :
    (orderCase inputs one trivial output nontrivial).size =
      10 + 4 * (geometry.orderWidth + 1) + nontrivial.size := by
  unfold orderCase orderGuard
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    ConstantWord.constantWord_size, trivial_branch_size]
  change 1 + (1 + (4 * (geometry.orderWidth + 1) + 1) + 1) +
    (1 + 5 + nontrivial.size) = 10 + 4 * (geometry.orderWidth + 1) + nontrivial.size
  omega

/-- Bounds apply to the real scoped circuit for each of the three independent components. -/
private structure D4ScopedSizeLimits {inner : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G inner) (roundLimit retryLimit recoveryLimit : Nat) : Prop where
  round : ∀ slot : Fin (capacity geometry),
    (roundWithPreparation scope.preparation scope.same scope.qubits
      (List.ofFn (scope.readouts slot)) scope.reset).size ≤ roundLimit
  retry : (RetryController.into (model := geometry.model G) scope.inputs.order
    scope.retry).size ≤ retryLimit
  recovery : (recover scope.inputs scope.reads (capacity geometry) scope.samples
    scope.output).size ≤ recoveryLimit

private def d4ScopedSizeBound (roundLimit retryLimit recoveryLimit : Nat) : Nat :=
  13 + 4 * (geometry.orderWidth + 1) + retryLimit +
    capacity geometry * (roundLimit + (4 * countBits geometry.orderWidth + 7)) + recoveryLimit

private lemma scoped_program_size_le {inner : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G inner) (roundLimit retryLimit recoveryLimit : Nat)
    (limits : D4ScopedSizeLimits geometry G scope roundLimit retryLimit recoveryLimit) :
    (ScopedRounds.program geometry G scope).size ≤
      d4ScopedSizeBound geometry roundLimit retryLimit recoveryLimit := by
  unfold ScopedRounds.program ScopedRounds.body d4ScopedSizeBound roundsWithPreparation
  rw [paid_order_branch_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size]
  have sampling := selectedSampling_size_le scope.reads (capacity geometry) roundLimit
    Fin.val (fun slot =>
      roundWithPreparation scope.preparation scope.same scope.qubits
        (List.ofFn (scope.readouts slot)) scope.reset) limits.round
  have retry := limits.retry
  have recovery := limits.recovery
  omega

/-- The actual outer allocation adds each retained/lexical node exactly once. -/
lemma canonicalCircuit_size_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (roundLimit retryLimit recoveryLimit : Nat)
    (limits : ∀ {inner : RuntimeCtx .quantum}
      (cells : Cells inner (controlShapes geometry ++ retryShapes geometry))
      (distinct : cells.Distinct) (lift : Transport (resultContext geometry G) inner)
      (same : (resultContext geometry G).quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix (resultContext geometry G) inner),
      D4ScopedSizeLimits geometry G (scopedRoundsAt geometry G fits cells distinct lift same
        extension) roundLimit retryLimit recoveryLimit) :
    (canonicalCircuit geometry G fits).size ≤
      8 + 2 * measurements geometry (capacity geometry) +
        2 * (resultShapes geometry).length +
        (controlShapes geometry ++ retryShapes geometry).length +
        d4ScopedSizeBound geometry roundLimit retryLimit recoveryLimit := by
  have workspaceBound : (scopedBody geometry G fits).size ≤
      (controlShapes geometry ++ retryShapes geometry).length +
        d4ScopedSizeBound geometry roundLimit retryLimit recoveryLimit := by
    unfold scopedBody withCellsWithQuantumWires
    apply withCellsWithQuantumWiresFrom_size_le
    intro inner cells distinct lift _ same extension
    exact scoped_program_size_le geometry G
      (scopedRoundsAt geometry G fits cells distinct lift same extension)
      roundLimit retryLimit recoveryLimit (limits cells distinct lift same extension)
  change 1 + 1 + (1 + (allocateReadouts geometry G (capacity geometry)).size +
    (1 + (RetainedCells.allocate (model := geometry.model G) (measured geometry G)
      (resultShapes geometry)).size + (scopedBody geometry G fits).size)) ≤ _
  rw [allocated_readouts_size, retained_cells_size]
  omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
