/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient.Resources
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Cardinality
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Cardinality
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-!
# Paid stored-modulus coefficient resources

A single native copy precedes the existing widened XGCD and signed reduction.
Their selected traces and durations retain the actual input-modulus copy.
The four persistent cells coexist with the larger active arithmetic scope.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open NumberTheory.XGCD.Native
open NumberTheory.Checked.Native
open NumberTheory.Checked.SignedReduction.Native

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- One real modulus copy and the existing widening, raw engine and signed reduction. -/
def sharedCoefficientEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordUnary .copy (width + 1)))] +
      ((ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.wordResize width (width + 1)))] +
        rawEnvelope model (width + 1)) + signedReductionEnvelope model width)

/-- The actual stored-modulus copy is charged at its selected native duration. -/
def sharedCoefficientDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) : Nat :=
  duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordUnary .copy (width + 1)))) +
      ((duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordResize width (width + 1)))) +
        rawDepthLimit (width + 1) duration) + signedReductionDepthLimit width duration)

/-- The shared-modulus operation satisfies the same independent linear event ceiling. -/
lemma sharedCoefficientEnvelope_card_le (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : (sharedCoefficientEnvelope model width).card ≤ 30 * width + 70 := by
  have raw := rawEnvelope_card model (width + 1)
  have signed := signedReductionEnvelope_card_le model width
  unfold sharedCoefficientEnvelope
  simp only [Multiset.card_add, ResourcePool.ofList, Multiset.coe_card,
    List.length_cons, List.length_nil]
  omega

private lemma coefficientBody_pool_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (coefficientBody denominator modulus scratch output).Path) :
    (coefficientBody denominator modulus scratch output).resourcePool path ≤
      sharedCoefficientEnvelope model width := by
  have loaded := congrArg ResourcePool.ofList (BitWord.bitWord_instruction_eventTrace
    (execution := model) (coefficientModulusCopy modulus scratch) path.1)
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (coefficientModulusCopy modulus scratch)).eventTrace
      path.1 ++
    ((withWidenedXgcd denominator (coefficientRead scratch.modulus) scratch.outputs).eventTrace
      path.2.1 ++ (withSignedReduction (coefficientRead scratch.outputs.rightCoefficient)
        (coefficientRead scratch.modulus) output).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add loaded.le (add_le_add (withWidenedXgcd_pool_le _ _ _ path.2.1)
    (withSignedReduction_pool_le _ _ _ path.2.2))

/-- All native counts include the copied modulus and total coefficient computation. -/
lemma sharedCoefficientIntoWord_pool_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (coefficientIntoWord denominator modulus output).Path) :
    (coefficientIntoWord denominator modulus output).resourcePool path ≤
      sharedCoefficientEnvelope model width := by
  exact withCellsFrom_property (Transport.id ctx) (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (transport.liftInput denominator)
      (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.resourcePool selected ≤ sharedCoefficientEnvelope model width)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => coefficientBody_pool_le _ _ _ _ selected) path

private lemma coefficientBody_duration_eventTrace
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (coefficientBody denominator modulus scratch output).Path) :
    (coefficientBody denominator modulus scratch output).depth duration path =
      (((coefficientBody denominator modulus scratch output).eventTrace path).map
        duration).sum := by
  have loaded :
      (BitWord.instruction (execution := model) (coefficientModulusCopy modulus scratch)).depth
        duration path.1 =
      (((BitWord.instruction (execution := model)
        (coefficientModulusCopy modulus scratch)).eventTrace path.1).map duration).sum := by
    rw [BitWord.bitWord_instruction_depth, BitWord.bitWord_instruction_eventTrace]
    rfl
  have signed : (withSignedReduction (coefficientRead scratch.outputs.rightCoefficient)
      (coefficientRead scratch.modulus) output).depth duration path.2.2 =
      (((withSignedReduction (coefficientRead scratch.outputs.rightCoefficient)
        (coefficientRead scratch.modulus) output).eventTrace path.2.2).map duration).sum := by
    exact (withSignedReduction_durationDepth _ _ _ duration path.2.2).trans
      (congrArg (fun events => (events.map duration).sum)
        (withSignedReduction_eventTrace _ _ _ path.2.2).symm)
  change _ + (_ + _) = (List.map duration
    ((BitWord.instruction (execution := model) (coefficientModulusCopy modulus scratch)).eventTrace
      path.1 ++
      ((withWidenedXgcd denominator (coefficientRead scratch.modulus) scratch.outputs).eventTrace
        path.2.1 ++ (withSignedReduction (coefficientRead scratch.outputs.rightCoefficient)
          (coefficientRead scratch.modulus) output).eventTrace path.2.2))).sum
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  exact congrArg₂ Nat.add loaded
    (congrArg₂ Nat.add (withWidenedXgcd_duration_eventTrace _ _ _ duration path.2.1) signed)

/-- Selected durations equal the actual native trace through every persistent scope. -/
lemma sharedCoefficientIntoWord_duration_eventTrace
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (coefficientIntoWord denominator modulus output).Path) :
    (coefficientIntoWord denominator modulus output).depth duration path =
      (((coefficientIntoWord denominator modulus output).eventTrace path).map duration).sum := by
  exact withCellsFrom_property (Transport.id ctx) (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (transport.liftInput denominator)
      (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected =>
      coefficientBody_duration_eventTrace _ _ _ _ duration selected) path

private lemma coefficientBody_depth_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (coefficientBody denominator modulus scratch output).Path) :
    (coefficientBody denominator modulus scratch output).depth duration path ≤
      sharedCoefficientDepthLimit width duration :=
  Nat.add_le_add (BitWord.bitWord_instruction_depth
    (execution := model) (coefficientModulusCopy modulus scratch) duration path.1).le
    (Nat.add_le_add (withWidenedXgcd_depth_le _ _ _ duration path.2.1)
      (withSignedReduction_depth_le _ _ _ duration path.2.2))

/-- The independent serial allowance bounds every selected stored-modulus coefficient path. -/
lemma sharedCoefficientIntoWord_depth_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (coefficientIntoWord denominator modulus output).Path) :
    (coefficientIntoWord denominator modulus output).depth duration path ≤
      sharedCoefficientDepthLimit width duration := by
  exact withCellsFrom_property (Transport.id ctx) (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (transport.liftInput denominator)
      (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected,
      code.depth duration selected ≤ sharedCoefficientDepthLimit width duration)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => coefficientBody_depth_le _ _ _ _ duration selected) path

private lemma coefficientBody_resident_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (coefficientBody denominator modulus scratch output).Path) :
    (coefficientBody denominator modulus scratch output).peakResidentSpace path ≤
      coefficientActiveSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_classical _ path.1).le.trans le_add_self
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (withWidenedXgcd_resident_le _ _ _ path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    · exact (withSignedReduction_resident_le _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

private lemma coefficientBody_auxiliary_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (coefficientBody denominator modulus scratch output).Path) :
    (coefficientBody denominator modulus scratch output).peakAuxiliarySpace path ≤
      coefficientActiveSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakAuxiliarySpace_classical _ path.1).le.trans le_add_self
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (withWidenedXgcd_auxiliary_le _ _ _ path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    · exact (withSignedReduction_auxiliary_le _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- The four persistent cells coexist with the larger active arithmetic allowance. -/
lemma sharedCoefficientIntoWord_resident_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (coefficientIntoWord denominator modulus output).Path) :
    (coefficientIntoWord denominator modulus output).peakResidentSpace path ≤
      ((coefficientShapes width).map SpacePool.ofShape).sum +
        coefficientActiveSpace model.kind width + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (transport.liftInput denominator)
      (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output))
    (coefficientActiveSpace model.kind width)
    (fun cells _ transport _ selected => coefficientBody_resident_le _ _ _ _ selected) path

/-- Auxiliary ownership counts those same cells and all caller context entries. -/
lemma sharedCoefficientIntoWord_auxiliary_le (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (coefficientIntoWord denominator modulus output).Path) :
    (coefficientIntoWord denominator modulus output).peakAuxiliarySpace path ≤
      ((coefficientShapes width).map SpacePool.ofShape).sum +
        coefficientActiveSpace model.kind width + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (transport.liftInput denominator)
      (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output))
    (coefficientActiveSpace model.kind width)
    (fun cells _ transport _ selected => coefficientBody_auxiliary_le _ _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
