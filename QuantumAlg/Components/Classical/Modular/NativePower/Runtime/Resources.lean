/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Construction
import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Depth
import all QuantumAlg.Components.Classical.Modular.NativePower.Full.Space

/-!
# Independent cost of runtime-modulus native power

Four actual setup/output operations surround the original exponent loop.
The full modulus copy is charged at width plus one. Both space projections
retain every caller cell and include all simultaneously live lexical scratch.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- Independent native-coordinate allowance, including the actual extended modulus copy. -/
def eventEnvelope (model : ExecutionModel) [BitWord.Selected model] (width exponentWidth : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.residueEncoding .unpack width))) +
    (ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy (width + 1)))) +
      (ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordUnary .increment width))) +
        (exponentEnvelope model width exponentWidth +
          ResourcePool.singleton (.classicalOperation
            (BitWord.selectedCoordinate (execution := model) (.wordUnary .copy width))))))

/-- Every complete path includes paid input conversion, modulus copying and terminal output. -/
lemma into_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).resourcePool path ≤
      eventEnvelope model width exponentWidth := by
  change (powerBody (model := model) modulus base exponent output).resourcePool path ≤ _
  simp only [Circuit.resourcePool, powerBody, Circuit.eventTrace,
    BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (nativePower_exponent_pool_le (wordRead (baseCell ctx width))
      (underPower exponent width) (wordRead (modulusCell ctx width))
      (accumulatorCell ctx width) path.2.2.2.1) le_rfl)))

/-- Independent duration of all actual dependencies, for any native event durations. -/
def depthBound (width exponentWidth : Nat) (duration : Resource.Event model → Nat) : Nat :=
  duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.residueEncoding .unpack width))) +
    duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy (width + 1)))) +
    duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .increment width))) +
    exponentWidth * (2 * multiplyDepth width duration) +
    duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy width)))

/-- The serial depth uses the very same selected exponent path and complete setup. -/
lemma into_depth_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).depth duration path ≤
      depthBound width exponentWidth duration := by
  change (powerBody (model := model) modulus base exponent output).depth duration path ≤ _
  rcases path with ⟨unpackPath, loadPath, initializePath, powerPath, copyPath⟩
  have powered := nativePower_exponent_depth_le (wordRead (baseCell ctx width))
    (underPower exponent width) (wordRead (modulusCell ctx width)) (accumulatorCell ctx width)
    duration powerPath
  simp only [powerBody, Circuit.depth_seq, BitWord.bitWord_instruction_depth]
  unfold depthBound
  change duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.residueEncoding .unpack width))) +
    (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy (width + 1)))) +
      (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordUnary .increment width))) +
        ((exponentCircuit (model := model) (wordRead (baseCell ctx width))
          (underPower exponent width) (wordRead (modulusCell ctx width))
          (accumulatorCell ctx width)).depth duration powerPath +
          duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.wordUnary .copy width)))))) ≤ _
  omega

/-- Unit duration charges four setup/output operations and at most six per exponent bit. -/
lemma into_unitDepth_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).depth (fun _ => 1) path ≤
      4 + 6 * exponentWidth := by
  have actual := into_depth_le modulus base exponent output (fun _ => 1) path
  simp only [depthBound, multiplyDepth] at actual
  omega

/-- Only the actual caller and five lexical allocation contexts are visited. -/
lemma into_visited (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (into (model := model) modulus base exponent output).visitedContexts path) :
    visited ∈ [ctx, modulusCtx ctx width, baseCtx ctx width, powerCtx ctx width,
      productCtx (powerCtx ctx width) width, divisionCtx (powerCtx ctx width) width] := by
  simp only [into, powerBody, BitWord.instruction, Circuit.visitedContexts,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | powered | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · have inner := nativePower_fold_visited (wordRead (baseCell ctx width))
      (wordRead (modulusCell ctx width)) (accumulatorCell ctx width)
      (List.ofFn (fun index : Fin exponentWidth =>
        CInputRef.wordBitGet (underPower exponent width) index)) path.2.2.2.1 visited powered
    exact List.mem_append_right [ctx, modulusCtx ctx width, baseCtx ctx width] inner
  · simp
  · simp
  · simp
  · simp

/-- Resident space retains the full caller and at most eight word widths plus two scratch bits. -/
lemma into_resident_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).peakResidentSpace path ≤
      ctx.residentSpace + powerSpace model.kind width := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  have member := into_visited modulus base exponent output path visited present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases model <;> intro axis
    all_goals cases axis <;> simp [powerSpace, modulusCtx, baseCtx, powerCtx,
      productCtx, divisionCtx, divisionShape, SpacePool.ofShape]
    all_goals omega

/-- Auxiliary space includes the same actual scratch without changing caller storage roles. -/
lemma into_auxiliary_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + powerSpace model.kind width := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  have member := into_visited modulus base exponent output path visited present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases model <;> intro axis
    all_goals cases axis <;> simp [powerSpace, modulusCtx, baseCtx, powerCtx,
      productCtx, divisionCtx, divisionShape, SpacePool.ofShape]
    all_goals omega

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime
