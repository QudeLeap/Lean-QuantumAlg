/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed

/-! # The read-in-place program fits the existing operation and chronological bounds -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

lemma into_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).resourcePool path ≤
      Runtime.eventEnvelope model width exponentWidth := by
  change (powerBody (model := model) modulus base exponent output).resourcePool path ≤ _
  have powered := nativePower_exponent_pool_le (wordRead (baseCell ctx width))
    (underPower exponent width) (underPower modulus width)
    (accumulatorCell ctx width) path.2.2.1
  simp only [Circuit.resourcePool, powerBody, Circuit.eventTrace,
    BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
  unfold Runtime.eventEnvelope
  exact add_le_add le_rfl ((add_le_add le_rfl (add_le_add powered le_rfl)).trans le_add_self)

lemma into_depth_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).depth duration path ≤
      Runtime.depthBound width exponentWidth duration := by
  change (powerBody (model := model) modulus base exponent output).depth duration path ≤ _
  rcases path with ⟨unpackPath, initializePath, powerPath, copyPath⟩
  have powered := nativePower_exponent_depth_le (wordRead (baseCell ctx width))
    (underPower exponent width) (underPower modulus width) (accumulatorCell ctx width)
    duration powerPath
  simp only [powerBody, Circuit.depth_seq, BitWord.bitWord_instruction_depth]
  unfold Runtime.depthBound
  change duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.residueEncoding .unpack width))) +
    (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .increment width))) +
      ((exponentCircuit (model := model) (wordRead (baseCell ctx width))
        (underPower exponent width) (underPower modulus width)
        (accumulatorCell ctx width)).depth duration powerPath +
        duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.wordUnary .copy width))))) ≤ _
  omega

lemma into_unitDepth_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).depth (fun _ => 1) path ≤
      4 + 6 * exponentWidth := by
  have bound := into_depth_le modulus base exponent output (fun _ => 1) path
  simp only [Runtime.depthBound, multiplyDepth] at bound
  omega

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed
