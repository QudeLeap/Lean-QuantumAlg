/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size.Bounds

/-! # Count all eight actual lexical recovery packages -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

noncomputable section

open Execution ClassicalWorkspace

variable {model : ExecutionModel}

private def sharedSlots (N : Nat) : Nat :=
  (LatticeCandidateSharedWorkspaceLayout.shapes N).length

private def candidateSlots (N : Nat) : Nat :=
  (LatticeCandidateSlotWorkspaceLayout.shapes N).length

private def stateSlots (N : Nat) : Nat :=
  (LatticePairStateWorkspaceLayout.shapes N).length

private def targetSlots (N : Nat) : Nat :=
  (LatticeWideTargetWorkspaceLayout.shapes N).length

private def lllSlots (N : Nat) : Nat :=
  (LatticeFixedFuelScratchWorkspaceLayout.shapes N).length

private def planeSlots (N : Nat) : Nat :=
  (LatticeNearestPlaneScratchWorkspaceLayout.shapes N).length

private def topSlots (N : Nat) : Nat :=
  (LatticeBatchRecoveryWorkspaceLayout.topShapes N).length

private def quadraticSlots (N : Nat) : Nat :=
  (QuadraticScratchLayout.shapes N).length

/-- This allowance is purely the eight lexical lists of allocated native cell shapes. -/
def recoveryWorkspaceCount (N : Nat) : Nat :=
  topSlots N + (sharedSlots N + (candidateSlots N + (stateSlots N +
    (targetSlots N + (lllSlots N + (planeSlots N + quadraticSlots N))))))

private lemma coreWorkspaces_size_le (ctx : RuntimeCtx model.kind) (N budget : Nat)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : LatticePairCoreWorkspace.Cells inner N)
      (transport : Transport ctx inner), LatticePairCoreWorkspace.Certificates transport cells →
        Circuit model inner inner)
    (bodyBound : ∀ {inner} cells transport certificates,
      (body (inner := inner) cells transport certificates).size ≤ budget) :
    (LatticePairCoreWorkspace.withWorkspaces ctx N body).size ≤
      sharedSlots N + (candidateSlots N + (stateSlots N + budget)) := by
  unfold LatticePairCoreWorkspace.withWorkspaces
  apply withCells_size_le ctx _ _ (candidateSlots N + (stateSlots N + budget))
  intro sharedCtx shared sharedDistinct rootTransport sharedSeparated
  apply withCells_size_le sharedCtx _ _ (stateSlots N + budget)
  intro candidateCtx candidate candidateDistinct candidateTransport candidateSeparated
  apply withCells_size_le candidateCtx _ _ budget
  intro inner state stateDistinct stateTransport stateSeparated
  exact bodyBound _ _ _

private lemma pairWorkspaces_size_le (ctx : RuntimeCtx model.kind) (N budget : Nat)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : LatticePairRecoveryWorkspace.Cells inner N)
      (transport : Transport ctx inner), LatticePairRecoveryWorkspace.Certificates transport cells →
        Circuit model inner inner)
    (bodyBound : ∀ {inner} cells transport certificates,
      (body (inner := inner) cells transport certificates).size ≤ budget) :
    (LatticePairRecoveryWorkspace.withWorkspaces ctx N body).size ≤
      sharedSlots N + (candidateSlots N + (stateSlots N +
        (targetSlots N + (lllSlots N + (planeSlots N + budget))))) := by
  unfold LatticePairRecoveryWorkspace.withWorkspaces
  apply coreWorkspaces_size_le ctx N (targetSlots N + (lllSlots N + (planeSlots N + budget)))
  intro coreCtx core coreTransport coreCertificates
  apply withCells_size_le coreCtx _ _ (lllSlots N + (planeSlots N + budget))
  intro targetCtx target targetDistinct targetTransport targetSeparated
  apply withCells_size_le targetCtx _ _ (planeSlots N + budget)
  intro lllCtx lll lllDistinct lllTransport lllSeparated
  apply withCells_size_le lllCtx _ _ budget
  intro inner plane planeDistinct planeTransport planeSeparated
  exact bodyBound _ _ _

/-- Exact real allocation adds one syntax node for each element of the eight shape lists. -/
lemma batchWorkspaces_size_le (ctx : RuntimeCtx model.kind) (N budget : Nat)
    (body : ∀ {topCtx inner : RuntimeCtx model.kind}
      (top : LatticeBatchRecoveryWorkspaceLayout.TopCells topCtx N), top.Distinct →
      (topTransport : Transport ctx topCtx) → top.TransportSeparated topTransport →
      (cells : LatticePairFactorWorkspaceSeparation.Cells inner N) →
      (pairTransport : Transport topCtx inner) →
      LatticePairFactorWorkspaceSeparation.Certificates pairTransport cells →
        Circuit model inner inner)
    (bodyBound : ∀ {topCtx inner} top distinct topTransport separated cells pairTransport cert,
      (body (topCtx := topCtx) (inner := inner) top distinct topTransport separated cells
        pairTransport cert).size ≤ budget) :
    (LatticeBatchRecoveryWorkspace.withWorkspaces ctx N body).size ≤
      recoveryWorkspaceCount N + budget := by
  unfold LatticeBatchRecoveryWorkspace.withWorkspaces recoveryWorkspaceCount
  simp only [Nat.add_assoc]
  apply withCells_size_le ctx _ _
    (sharedSlots N + (candidateSlots N + (stateSlots N +
      (targetSlots N + (lllSlots N + (planeSlots N + (quadraticSlots N + budget)))))))
  intro topCtx top topDistinct topTransport topSeparated
  apply pairWorkspaces_size_le topCtx N (quadraticSlots N + budget)
  intro pairCtx pair pairTransport pairCertificates
  apply withCells_size_le pairCtx _ _ budget
  intro inner quadratic distinct transport separated
  exact bodyBound _ _ _ _ _ _ _

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
