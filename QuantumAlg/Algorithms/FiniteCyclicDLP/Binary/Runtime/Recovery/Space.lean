/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Space
import all QuantumAlg.Components.Classical.FirstAccepted.Resources

/-! # The retained result and paid attempt loop reuse the actual lexical recovery cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => Geometry.model geometry G
local notation "t" => Geometry.phaseWidth geometry

private lemma recoverSampleChecks_resident_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (refs : AttemptRefs ctx t)
    (path : (recoverSampleChecks inputs sample refs).Path) :
    (recoverSampleChecks inputs sample refs).peakResidentSpace path ≤
      floorScratchSpace .quantum t + ctx.residentSpace := by
  let floorCode := floorIntoCells (model := m) inputs.order sample
    refs.inverseSuccess refs.candidate refs.reconstruction
  let gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1)
  let value := CInputRef.storage refs.candidate.toCStorageRef
  let verify := groupCheck (gates := gates) (oracles := geometry.oracleModel)
    inputs.generator inputs.target value refs.powerEqualsTarget
  let raw := BitWord.instruction (execution := m) (rawAcceptanceOp refs)
  let final := BitWord.instruction (execution := m) (candidateAcceptanceOp refs)
  have tail : (verify.seq (raw.seq final)).peakResidentSpace path.2 ≤ ctx.residentSpace := by
    have groupSpace := groupCheck_resident_le (gates := gates) (oracles := geometry.oracleModel)
      inputs.generator inputs.target value refs.powerEqualsTarget path.2.1
    refine (Circuit.peakResidentSpace_seq verify (raw.seq final) path.2).le.trans
      (SpacePool.max_le groupSpace ?_)
    refine (Circuit.peakResidentSpace_seq raw final path.2.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (Circuit.peakResidentSpace_classical _ path.2.2.1).le
    · exact (Circuit.peakResidentSpace_classical _ path.2.2.2).le
  refine (Circuit.peakResidentSpace_seq floorCode (verify.seq (raw.seq final)) path).le.trans
    (SpacePool.max_le ?_ (tail.trans le_add_self))
  exact floorIntoCells_resident_le (model := m) (ctx := ctx) inputs.order sample
    refs.inverseSuccess refs.candidate refs.reconstruction path.1

private def attemptScratchSpace (width : Nat) : SpacePool .quantum :=
  ((attemptShapes width).map SpacePool.ofShape).sum + floorScratchSpace .quantum width

private lemma recoverSample_resident_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry))
    (selection : FirstAccepted.Refs ctx t)
    (path : (recoverSample inputs sample selection).Path) :
    (recoverSample inputs sample selection).peakResidentSpace path ≤
      attemptScratchSpace t + ctx.residentSpace := by
  unfold recoverSample withCells
  refine withCellsFrom_resident_le (model := m) (Transport.id ctx) (attemptShapes t)
    (fun cells _ move _ =>
      let refs := attemptRefs cells
      (recoverSampleChecks (liftInputs inputs move) (move.liftInput sample) refs).seq
        (FirstAccepted.circuit ⟨.storage refs.acceptedCandidate.toCStorageRef,
          .storage refs.candidate.toCStorageRef⟩ (liftSelector selection move)))
    (floorScratchSpace .quantum t) ?_ path
  intro inner cells distinct move separated selected
  let refs := attemptRefs cells
  let checks := recoverSampleChecks (liftInputs inputs move) (move.liftInput sample) refs
  let decideInputs : FirstAccepted.Inputs inner t :=
    ⟨.storage refs.acceptedCandidate.toCStorageRef, .storage refs.candidate.toCStorageRef⟩
  let choose := FirstAccepted.circuit (model := m) decideInputs (liftSelector selection move)
  refine (Circuit.peakResidentSpace_seq checks choose selected).le.trans (SpacePool.max_le ?_ ?_)
  · exact recoverSampleChecks_resident_le (liftInputs inputs move) (move.liftInput sample)
      refs selected.1
  · exact (FirstAccepted.firstAccepted_resident_le decideInputs (liftSelector selection move)
      selected.2).trans le_add_self

private def recoveryScratchSpace (width : Nat) : SpacePool .quantum :=
  ((selectorShapes width).map SpacePool.ofShape).sum + attemptScratchSpace width

/-- The same recovery code keeps a single reused attempt workspace for all chosen paths. -/
lemma recover_resident_le {countWidth : Nat} (inputs : Inputs geometry G ctx)
    (reads : RetryReads ctx countWidth) (capacity : Nat)
    (samples : Fin capacity → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (path : (recover inputs reads capacity samples output).Path) :
    (recover inputs reads capacity samples output).peakResidentSpace path ≤
      recoveryScratchSpace t + ctx.residentSpace := by
  unfold recover withCells
  refine withCellsFrom_resident_le (model := m) (Transport.id ctx) (selectorShapes t)
    (fun cells _ move _ =>
      let selection := selectorRefs cells
      (selectedSampling (liftRetryReads reads move) capacity Fin.val (fun slot =>
        recoverSample (liftInputs inputs move) (move.liftInput (samples slot)) selection)).seq
        (BitWord.instruction (execution := m) (selectionPack selection (move.liftWrite output))))
    (attemptScratchSpace t) ?_ path
  intro inner cells distinct move separated selected
  let refs := selectorRefs cells
  let round := fun i : Fin capacity => recoverSample (liftInputs inputs move)
    (move.liftInput (samples i)) refs
  let run := selectedSampling (liftRetryReads reads move) capacity Fin.val round
  let pack := BitWord.instruction (execution := m) (selectionPack refs (move.liftWrite output))
  refine (Circuit.peakResidentSpace_seq run pack selected).le.trans (SpacePool.max_le ?_ ?_)
  · exact selectedSampling_resident_le (liftRetryReads reads move) capacity Fin.val round _
      le_add_self (fun i => recoverSample_resident_le (liftInputs inputs move)
        (move.liftInput (samples i)) refs) selected.1
  · exact (Circuit.peakResidentSpace_classical _ selected.2).le.trans le_add_self

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
