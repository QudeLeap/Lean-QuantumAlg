/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Canonical
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Space
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Resources

/-! # Independent resident scratch allowance for both actual execution arms -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines RetryController
open ClassicalRoutines.FiniteCyclicDLP.Trivial.Native

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => geometry.model G
local notation "n" => geometry.orderWidth
local notation "t" => geometry.phaseWidth

private def activeScopeSpace : SpacePool .quantum :=
  SpacePool.max (zeroActiveSpace (model := m) t)
    (SpacePool.max (preparationScratchSpace geometry) (recoveryScratchSpace t))

private lemma orderGuard_resident_le {ctx : RuntimeCtx .quantum}
    (inputs : Inputs geometry G ctx) (one : CWriteRef ctx (.unsignedWord (n + 1)))
    (flag : CWriteRef ctx .bit) (path : (orderGuard inputs one flag).Path) :
    (orderGuard inputs one flag).peakResidentSpace path ≤ ctx.residentSpace := by
  let load := ConstantWord.circuit (model := m) one 1
  let compare := BitWord.instruction (execution := m) (orderComparison inputs one flag)
  refine (Circuit.peakResidentSpace_seq load compare path).le.trans (SpacePool.max_le ?_ ?_)
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visit present
    let digits := List.ofFn (ConstantWord.constantBits (n + 1) 1)
    exact (ConstantWord.constantWord_fold_visited (model := m) one digits path.1 visit present) ▸
      le_rfl
  · exact (Circuit.peakResidentSpace_classical _ path.2).le

private lemma staged_resident_le {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (prepare sample recover : Circuit model ctx ctx)
    (path : (prepare.seq (sample.seq recover)).Path)
    (sampleExtra recoverExtra : SpacePool model.kind)
    (prepared : prepare.peakResidentSpace path.1 ≤ ctx.residentSpace)
    (sampled : sample.peakResidentSpace path.2.1 ≤ sampleExtra + ctx.residentSpace)
    (recovered : recover.peakResidentSpace path.2.2 ≤ recoverExtra + ctx.residentSpace) :
    (prepare.seq (sample.seq recover)).peakResidentSpace path ≤
      SpacePool.max sampleExtra recoverExtra + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq prepare (sample.seq recover) path).le.trans
    (SpacePool.max_le (prepared.trans le_add_self) ?_)
  exact (Circuit.peakResidentSpace_seq sample recover path.2).le.trans
    (SpacePool.max_le (sampled.trans (add_le_add (SpacePool.le_max_left _ _) le_rfl))
      (recovered.trans (add_le_add (SpacePool.le_max_right _ _) le_rfl)))

private lemma rounds_resident_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx)
    (path : (ScopedRounds.body geometry G scope).Path)
    (prepared : ∀ p : scope.preparation.Path, scope.preparation.peakResidentSpace p ≤
      preparationScratchSpace geometry + ctx.residentSpace) :
    (ScopedRounds.body geometry G scope).peakResidentSpace path ≤
      SpacePool.max (preparationScratchSpace geometry) (recoveryScratchSpace t) +
        ctx.residentSpace := by
  let calibrate := RetryController.into (model := m) scope.inputs.order scope.retry
  let round := fun slot : Fin (capacity geometry) =>
    roundWithPreparation scope.preparation scope.same scope.qubits (List.ofFn (scope.readouts
      slot)) scope.reset
  let sampling := selectedSampling scope.reads (capacity geometry) Fin.val round
  let recovery := recover scope.inputs scope.reads (capacity geometry) scope.samples scope.output
  let joined := calibrate.seq (sampling.seq recovery)
  let actual : joined.Path := path
  have calibration := calibration_resident_le (model := m) (ctx := ctx) scope.retry
    scope.inputs.order actual.1
  have sampleBound := selectedSampling_resident_le (model := m) (ctx := ctx) scope.reads
    (capacity geometry) Fin.val round (preparationScratchSpace geometry + ctx.residentSpace)
    le_add_self (fun slot roundPath => round_resident_le scope.preparation scope.same scope.qubits
      (List.ofFn (scope.readouts slot)) scope.reset _ roundPath (prepared roundPath.1.1)) actual.2.1
  have recoveryBound := recover_resident_le scope.inputs scope.reads (capacity geometry)
    scope.samples scope.output actual.2.2
  exact staged_resident_le calibrate sampling recovery actual (preparationScratchSpace geometry)
    (recoveryScratchSpace t) calibration sampleBound recoveryBound

private lemma scopedRounds_resident_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx)
    (path : (ScopedRounds.program geometry G scope).Path)
    (prepared : ∀ p : scope.preparation.Path, scope.preparation.peakResidentSpace p ≤
      preparationScratchSpace geometry + ctx.residentSpace) :
    (ScopedRounds.program geometry G scope).peakResidentSpace path ≤
      activeScopeSpace geometry G + ctx.residentSpace := by
  let guard := orderGuard scope.inputs scope.one scope.trivial
  let zero := zeroInto (model := m) scope.output
  let body := ScopedRounds.body geometry G scope
  let branches := Circuit.ifBit (.storage scope.trivial.toCStorageRef) zero body
  refine (Circuit.peakResidentSpace_seq guard branches path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (orderGuard_resident_le geometry G scope.inputs scope.one scope.trivial path.1).trans
      le_add_self
  · cases path.2 with
    | inl p =>
      exact (zeroInto_resident_le (model := m) (ctx := ctx) scope.output p).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    | inr p =>
      exact (rounds_resident_le geometry G scope p prepared).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Geometry and the original finite group fix the whole scratch allowance before execution. -/
def runtimeScratchSpace : SpacePool .quantum :=
  (((controlShapes geometry ++ retryShapes geometry)).map SpacePool.ofShape).sum +
    activeScopeSpace geometry G

/-- The entire actual scoped body fits the independent paid workspace bound. -/
lemma scopedBody_resident_le (fits : n + 1 ≤ t) (path : (scopedBody geometry G fits).Path) :
    (scopedBody geometry G fits).peakResidentSpace path ≤
      runtimeScratchSpace geometry G + (resultContext geometry G).residentSpace := by
  unfold scopedBody withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_resident_le (model := m)
    (Transport.id (resultContext geometry G)) rfl (controlShapes geometry ++ retryShapes geometry)
    (fun cells distinct move _ same extension =>
      scopedBodyAt geometry G fits cells distinct move same extension)
    (activeScopeSpace geometry G) ?_ path
  intro inner cells distinct move separated same extension selected
  let scope := scopedRoundsAt geometry G fits cells distinct move same extension
  let terminal : RuntimeCtx .quantum := inner
  let reserve : SpacePool .quantum := preparationScratchSpace geometry + terminal.residentSpace
  have actual (prepPath : scope.preparation.Path) :
      scope.preparation.peakResidentSpace prepPath ≤ reserve := by
    let kept := RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
      readoutPrefix geometry G (capacity geometry)
    let prior := ownedWorkspacePrefix extension ++ kept
    let after := (inputContext geometry G).entries
    have owned : inner.entries = prior ++ .ownedLayout ⟨3⟩ geometry.layout :: after :=
      extension.preservesEntry _ _ _ (result_entries geometry G)
    exact prepareOwned_resident_le geometry G prior after ⟨3⟩ owned scope.inputs.order fits
      prepPath
  exact scopedRounds_resident_le geometry G scope selected actual

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
