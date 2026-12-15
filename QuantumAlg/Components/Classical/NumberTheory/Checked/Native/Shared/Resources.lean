/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Program
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Cardinality
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Selection.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-!
# Resources of checked inversion with a paid stored-modulus copy

One actual word copy precedes the unchanged widened XGCD and gcd-controlled
signed reduction. Every selected path retains its full native event duration.
The four persistent cells coexist with the maximum active arithmetic scope;
the widened engine and later decision/reduction scopes are not simultaneous.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular SignedReduction XGCD.Native
open SignedReduction.Native Modular.Reduce.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The copied modulus, denominator resize, raw engine and actual checked branch allowance. -/
def checkedInverseEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordUnary .copy (width + 1)))] +
      ((ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordResize width (width + 1)))] +
        rawEnvelope model (width + 1)) + checkedSelectionEnvelope model width)

/-- The paid copy retains its actual selected duration before the two arithmetic phases. -/
def checkedInverseDepthLimit (width : Nat) (duration : Resource.Event model → Nat) : Nat :=
  duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordUnary .copy (width + 1)))) +
      ((duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordResize width (width + 1)))) +
        rawDepthLimit (width + 1) duration) + checkedSelectionDepthLimit width duration)

/-- Every native coordinate, including the real gcd decision, fits a width-linear allowance. -/
lemma checkedInverseEnvelope_card_le (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : (checkedInverseEnvelope model width).card ≤ 30 * width + 72 := by
  have raw := rawEnvelope_card model (width + 1)
  have selected := checkedSelectionEnvelope_card_le model width
  unfold checkedInverseEnvelope
  simp only [Multiset.card_add, ResourcePool.ofList, Multiset.coe_card,
    List.length_cons, List.length_nil]
  omega

/-- The paid copy is followed by actual raw-engine events and the selected coefficient arm. -/
lemma checkedInverseBody_eventTrace (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).Path) :
    (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordUnary .copy (width + 1)))] ++
      ((withWidenedXgcd (model := model) denominator (decisionRead modulus) outputs).eventTrace
        path.2.1 ++ (checkedDecisionEvents model width ++
        (Circuit.ifBit (decisionRead success)
          (withSignedReduction (model := model) (decisionRead outputs.rightCoefficient)
            (decisionRead modulus) inverse) (.id ctx)).eventTrace path.2.2.2)) := by
  change (BitWord.instruction (execution := model) (modulusCopy source modulus)).eventTrace
    path.1 ++ (_ ++ ((withUnitDecision (model := model) (decisionRead outputs.gcd)
      success).eventTrace path.2.2.1 ++ _)) = _
  rw [BitWord.bitWord_instruction_eventTrace, withUnitDecision_eventTrace]
  rfl

private lemma checked_body_pool_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).Path) :
    (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).resourcePool path ≤
      checkedInverseEnvelope model width := by
  have loaded := congrArg ResourcePool.ofList (BitWord.bitWord_instruction_eventTrace
    (execution := model) (modulusCopy source modulus) path.1)
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (modulusCopy source modulus)).eventTrace path.1 ++
    ((withWidenedXgcd (model := model) denominator (decisionRead modulus) outputs).eventTrace
      path.2.1 ++
      (checkedCoefficientSelection (model := model) (decisionRead outputs.gcd)
        (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse).eventTrace
          path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add loaded.le (add_le_add (withWidenedXgcd_pool_le _ _ _ path.2.1)
    (checkedCoefficientSelection_pool_le _ _ _ _ _ path.2.2))

/-- Every complete path includes the paid copy and its actual checked arithmetic. -/
lemma withCheckedInverse_pool_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (withCheckedInverse (model := model) denominator source success inverse).resourcePool path ≤
      checkedInverseEnvelope model width := by
  exact withCellsFrom_pool_le (Transport.id ctx) (checkedInverseShapes width)
    (fun cells _ transport _ => checkedInverseBody (model := model)
      (transport.liftInput denominator) (transport.liftInput source)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse))
    (checkedInverseEnvelope model width)
    (fun cells _ transport _ selected => checked_body_pool_le _ _ _ _ _ _ selected) path

/-- The native instruction count of this same complete path satisfies the linear ceiling. -/
lemma withCheckedInverse_card_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    ((withCheckedInverse (model := model) denominator source success inverse).resourcePool
      path).card ≤ 30 * width + 72 :=
  (Multiset.card_le_card (withCheckedInverse_pool_le source denominator success inverse path)).trans
    (checkedInverseEnvelope_card_le model width)

private lemma checked_body_duration_trace (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).Path) :
    (checkedInverseBody (model := model) denominator source modulus outputs success inverse).depth
      duration path =
      (((checkedInverseBody (model := model) denominator source modulus outputs success
        inverse).eventTrace path).map
        duration).sum := by
  have loaded :
      (BitWord.instruction (execution := model) (modulusCopy source modulus)).depth
        duration path.1 =
      (((BitWord.instruction (execution := model) (modulusCopy source modulus)).eventTrace
        path.1).map duration).sum := by
    rw [BitWord.bitWord_instruction_depth, BitWord.bitWord_instruction_eventTrace]
    rfl
  have widened := withWidenedXgcd_duration_eventTrace denominator (decisionRead modulus)
    outputs duration path.2.1
  have selected := checkedCoefficientSelection_duration_eventTrace (decisionRead outputs.gcd)
    (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse duration path.2.2
  change (BitWord.instruction (execution := model) (modulusCopy source modulus)).depth
    duration path.1 +
    ((withWidenedXgcd (model := model) denominator (decisionRead modulus) outputs).depth duration
      path.2.1 +
      (checkedCoefficientSelection (model := model) (decisionRead outputs.gcd)
        (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse).depth
          duration path.2.2) = _
  refine (congrArg₂ Nat.add loaded (congrArg₂ Nat.add widened selected)).trans ?_
  change _ =
    (((BitWord.instruction (execution := model) (modulusCopy source modulus)).eventTrace path.1 ++
    ((withWidenedXgcd (model := model) denominator (decisionRead modulus) outputs).eventTrace
      path.2.1 ++
      (checkedCoefficientSelection (model := model) (decisionRead outputs.gcd)
        (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse).eventTrace
          path.2.2)).map duration).sum
  simp only [List.map_append, List.sum_append]
  rfl

/-- Every actual complete path has exactly the serial duration of its own emitted instructions. -/
lemma withCheckedInverse_duration_eventTrace (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (withCheckedInverse (model := model) denominator source success inverse).depth duration path =
      (((withCheckedInverse (model := model) denominator source success inverse).eventTrace
        path).map duration).sum := by
  exact withCellsFrom_property (Transport.id ctx) (checkedInverseShapes width)
    (fun cells _ transport _ => checkedInverseBody (model := model)
      (transport.liftInput denominator) (transport.liftInput source)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => checked_body_duration_trace _ _ _ _ _ _ duration selected)
    path

private lemma checked_body_depth_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).Path) :
    (checkedInverseBody (model := model) denominator source modulus outputs success inverse).depth
      duration path ≤
      checkedInverseDepthLimit width duration :=
  Nat.add_le_add (BitWord.bitWord_instruction_depth
    (execution := model) (modulusCopy source modulus) duration path.1).le
    (Nat.add_le_add (withWidenedXgcd_depth_le _ _ _ duration path.2.1)
      (checkedCoefficientSelection_depth_le _ _ _ _ _ duration path.2.2))

/-- The serial allowance bounds every path, including the unsuccessful gcd branch. -/
lemma withCheckedInverse_depth_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (withCheckedInverse (model := model) denominator source success inverse).depth duration path ≤
      checkedInverseDepthLimit width duration := by
  exact withCellsFrom_depth_le (Transport.id ctx) (checkedInverseShapes width)
    (fun cells _ transport _ => checkedInverseBody (model := model)
      (transport.liftInput denominator) (transport.liftInput source)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse)) duration
    (checkedInverseDepthLimit width duration)
    (fun cells _ transport _ selected => checked_body_depth_le _ _ _ _ _ _ duration selected) path

private lemma checked_body_resident_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).Path) :
    (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).peakResidentSpace path ≤
      checkedInverseActiveSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_classical _ path.1).le.trans le_add_self
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (withWidenedXgcd_resident_le _ _ _ path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    · exact (checkedCoefficientSelection_resident_le _ _ _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

private lemma checked_body_auxiliary_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).Path) :
    (checkedInverseBody (model := model) denominator source modulus outputs success
      inverse).peakAuxiliarySpace path ≤
      checkedInverseActiveSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakAuxiliarySpace_classical _ path.1).le.trans le_add_self
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (withWidenedXgcd_auxiliary_le _ _ _ path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    · exact (checkedCoefficientSelection_auxiliary_le _ _ _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- All four persistent cells coexist with the larger active lexical allowance. -/
lemma withCheckedInverse_resident_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (withCheckedInverse (model := model) denominator source success inverse).peakResidentSpace
      path ≤
      ((checkedInverseShapes width).map SpacePool.ofShape).sum +
        checkedInverseActiveSpace model.kind width + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (checkedInverseShapes width)
    (fun cells _ transport _ => checkedInverseBody (model := model)
      (transport.liftInput denominator) (transport.liftInput source)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse))
    (checkedInverseActiveSpace model.kind width)
    (fun cells _ transport _ selected => checked_body_resident_le _ _ _ _ _ _ selected) path

/-- Auxiliary ownership includes the same real internal lifetimes and every caller context cell. -/
lemma withCheckedInverse_auxiliary_le (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (withCheckedInverse (model := model) denominator source success inverse).peakAuxiliarySpace
      path ≤
      ((checkedInverseShapes width).map SpacePool.ofShape).sum +
        checkedInverseActiveSpace model.kind width + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (checkedInverseShapes width)
    (fun cells _ transport _ => checkedInverseBody (model := model)
      (transport.liftInput denominator) (transport.liftInput source)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse))
    (checkedInverseActiveSpace model.kind width)
    (fun cells _ transport _ selected => checked_body_auxiliary_le _ _ _ _ _ _ selected) path

/-- Any cost that ignores classical operations vanishes on the entire checked allowance. -/
lemma checkedInverseDepthLimit_zero (width : Nat) (duration : Resource.Event model → Nat)
    (classicalZero : ∀ coordinate, duration (.classicalOperation coordinate) = 0) :
    checkedInverseDepthLimit width duration = 0 := by
  simp [checkedInverseDepthLimit, rawDepthLimit, checkedSelectionDepthLimit,
    signedReductionDepthLimit, XGCD.Native.initializationEvents, activeEvents,
    XGCD.coefficientUpdateEvents, rawOutputEvents, checkedDecisionEvents, signClassificationEvents,
    signedMagnitudeEvents, reductionEvents, finalCorrectionEvents, negativeCorrectionEvents,
    classicalZero]

/-- In particular every actual path has zero quantum-only native duration. -/
lemma withCheckedInverse_depth_zero (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (classicalZero : ∀ coordinate, duration (.classicalOperation coordinate) = 0)
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (withCheckedInverse (model := model) denominator source success inverse).depth
      duration path = 0 :=
  Nat.eq_zero_of_le_zero ((withCheckedInverse_depth_le source denominator success inverse
    duration path).trans (checkedInverseDepthLimit_zero width duration classicalZero).le)

/-- The same complete event list has zero quantum-only cost, on either gcd branch. -/
lemma withCheckedInverse_trace_weight_zero
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (denominator : CInputRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (weight : Resource.Event model → Nat)
    (classicalZero : ∀ coordinate, weight (.classicalOperation coordinate) = 0)
    (path : (withCheckedInverse (model := model) denominator source success inverse).Path) :
    (((withCheckedInverse (model := model) denominator source success inverse).eventTrace path).map
      weight).sum = 0 :=
  (withCheckedInverse_duration_eventTrace source denominator success inverse weight path).symm.trans
    (withCheckedInverse_depth_zero source denominator success inverse weight classicalZero path)

/-- All charged persistent and active scratch spaces are classical at every dimension. -/
lemma checkedInverseScratch_quantumSystems (width : Nat) (dimension : ℕ+) :
    (((checkedInverseShapes width).map (SpacePool.ofShape (kind := .quantum))).sum +
      checkedInverseActiveSpace .quantum width) (.quantumSystems dimension) = 0 := rfl

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
