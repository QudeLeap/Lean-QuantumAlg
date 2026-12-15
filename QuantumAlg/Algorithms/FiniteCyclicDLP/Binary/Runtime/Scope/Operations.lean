/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Operations

/-! # The actual classical word allowance covers guards, calibrated sampling and paid recovery -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines RetryController
open ClassicalRoutines.FiniteCyclicDLP.Trivial.Native

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "runtimeModel" => geometry.model G

private def samplingWorkLimit : Nat :=
  capacity geometry * (slotComparisonWork runtimeModel (countBits geometry.orderWidth) +
    ownedPreparationSize geometry)

private def recoveryWorkLimit : Nat :=
  recoveryOperationLimit geometry G (countBits geometry.orderWidth) (capacity geometry)

private def bodyWorkLimit : Nat :=
  operationLimit geometry.orderWidth geometry.phaseWidth +
    (samplingWorkLimit geometry G + recoveryWorkLimit geometry G)

/-- Add the paid original order guard to the larger of the actual two branch budgets. -/
def nativeOperationBudget : Nat :=
  (4 * (geometry.orderWidth + 1) + 3) + max 2 (bodyWorkLimit geometry G)

private lemma guard_operationWork_le {ctx : RuntimeCtx .quantum}
    (inputs : Inputs geometry G ctx) (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1)))
    (flag : CWriteRef ctx .bit) (path : (orderGuard inputs one flag).Path) :
    operationWork (orderGuard inputs one flag) path ≤ 4 * (geometry.orderWidth + 1) + 3 := by
  let guard := orderGuard inputs one flag
  have single : SinglePass guard :=
    ⟨literal_singlePass (model := runtimeModel) one 1 true, True.intro⟩
  refine (operationWork_le_size guard single path).trans_eq ?_
  unfold guard orderGuard
  rw [Circuit.circuit_seq_size, literalConstant_size]
  change 1 + (4 * (geometry.orderWidth + 1) + 1) + 1 = _
  omega

private lemma scopedRounds_body_operationWork_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (path : (ScopedRounds.body geometry G scope).Path)
    (preparation : ∀ p : scope.preparation.Path,
      operationWork scope.preparation p ≤ ownedPreparationSize geometry) :
    operationWork (ScopedRounds.body geometry G scope) path ≤ bodyWorkLimit geometry G := by
  let calibration := RetryController.into (model := runtimeModel) scope.inputs.order scope.retry
  let rounds (slot : Fin (capacity geometry)) := roundWithPreparation scope.preparation scope.same
    scope.qubits (List.ofFn (scope.readouts slot)) scope.reset
  let sampling := selectedSampling scope.reads (capacity geometry) Fin.val rounds
  let recovery := recover scope.inputs scope.reads (capacity geometry) scope.samples scope.output
  have calibrated : operationWork calibration path.1 ≤
      operationLimit geometry.orderWidth geometry.phaseWidth :=
    calibration_operations_le (model := runtimeModel) (ctx := ctx)
      (n := geometry.orderWidth) (t := geometry.phaseWidth) scope.retry scope.inputs.order
      operationWeight (fun _ => le_rfl) path.1
  have sampled : operationWork sampling path.2.1 ≤ samplingWorkLimit geometry G :=
    selectedSampling_operationWork_le (model := runtimeModel) scope.reads (capacity geometry)
      Fin.val rounds (ownedPreparationSize geometry) (fun slot chosen =>
        (round_operationWork scope.preparation scope.same scope.qubits
          (List.ofFn (scope.readouts slot)) scope.reset chosen).le.trans
          (preparation chosen.1.1)) path.2.1
  have recovered : operationWork recovery path.2.2 ≤ recoveryWorkLimit geometry G :=
    recover_operationWork_le scope.inputs scope.reads (capacity geometry) scope.samples
      scope.output path.2.2
  change operationWork (calibration.seq (sampling.seq recovery)) path ≤ _
  exact seq_operationWork_le calibration (sampling.seq recovery) path calibrated
    (seq_operationWork_le sampling recovery path.2 sampled recovered)

private lemma scopedRounds_operationWork_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (path : (ScopedRounds.program geometry G scope).Path)
    (preparation : ∀ p : scope.preparation.Path,
      operationWork scope.preparation p ≤ ownedPreparationSize geometry) :
    operationWork (ScopedRounds.program geometry G scope) path ≤ nativeOperationBudget geometry G
      := by
  let guard := orderGuard scope.inputs scope.one scope.trivial
  let zero := zeroInto (model := runtimeModel) scope.output
  let many := ScopedRounds.body geometry G scope
  let choose := Circuit.ifBit (.storage scope.trivial.toCStorageRef) zero many
  change operationWork (guard.seq choose) path ≤ _
  rw [operationWork_seq guard choose path]
  apply Nat.add_le_add (guard_operationWork_le geometry G scope.inputs scope.one scope.trivial
    path.1)
  cases path.2 with
  | inl selected =>
    change operationWork zero selected ≤ _
    unfold operationWork
    rw [zeroInto_resourcePool]
    exact (by simp [zeroEvents, operationWeight] :
      ResourcePool.weightedCount operationWeight
        (ResourcePool.ofList (zeroEvents runtimeModel geometry.phaseWidth)) = 2).le.trans
          (le_max_left _ _)
  | inr selected =>
    exact (scopedRounds_body_operationWork_le geometry G scope selected preparation).trans
      (le_max_right _ _)

/-- Lexical workspace opening and release do not emit unaccounted native word instructions. -/
lemma scopedBody_operationWork_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (scopedBody geometry G fits).Path) :
    operationWork (scopedBody geometry G fits) path ≤ nativeOperationBudget geometry G := by
  unfold scopedBody withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_property (model := runtimeModel)
    (Transport.id (resultContext geometry G)) rfl (controlShapes geometry ++ retryShapes geometry)
    (fun cells distinct move _ same extension =>
      scopedBodyAt geometry G fits cells distinct move same extension)
    (fun _ _ code => ∀ chosen, operationWork code chosen ≤ nativeOperationBudget geometry G)
    (fun _ _ _ _ _ _ bounded selected => bounded selected) ?_ path
  intro inner cells distinct move separated same extension selected
  let scope := scopedRoundsAt geometry G fits cells distinct move same extension
  apply scopedRounds_operationWork_le geometry G scope selected
  intro active
  let kept := RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
    readoutPrefix geometry G (capacity geometry)
  let prior := ownedWorkspacePrefix extension ++ kept
  let after := (inputContext geometry G).entries
  have owned : inner.entries = prior ++ .ownedLayout ⟨3⟩ geometry.layout :: after :=
    extension.preservesEntry _ _ _ (result_entries geometry G)
  exact prepareOwned_operations_le geometry G prior after ⟨3⟩ owned scope.inputs.order fits active

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
