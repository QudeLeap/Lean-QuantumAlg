/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Budget
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Accounting
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Resources
import all QuantumAlg.Core.Execution.Trace.Composition

/-!
# Same-path resources of runtime candidate validation

The independent power allowance is followed by the original three actual
comparison events. Those checks use existing cells, preserve both space
projections and add their real serial depth. Static size includes both stored
power arms and every comparison/sequence node, independently of input values.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Modular.NativePower.Runtime

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {modulusWidth candidateWidth : Nat}

/-- Independent native-coordinate allowance for power and all three stored checks. -/
def validationEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (modulusWidth candidateWidth : Nat) : ResourcePool model :=
  Modular.NativePower.Runtime.eventEnvelope model modulusWidth candidateWidth +
    ResourcePool.ofList (validationEvents model modulusWidth candidateWidth)

/-- Independent serial duration allowance for the same power path and three comparisons. -/
def validationDepthBound (modulusWidth candidateWidth : Nat)
    (duration : Resource.Event model → Nat) : Nat :=
  Modular.NativePower.Runtime.depthBound modulusWidth candidateWidth duration +
    ((validationEvents model modulusWidth candidateWidth).map duration).sum

/-- Static node allowance determined only by the actual candidate word width. -/
public def validationCodeSize (candidateWidth : Nat) : Nat := 18 * candidateWidth + 18

variable (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
  (base : CInputRef ctx (.canonicalResidue modulusWidth))
  (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
  (one : CInputRef ctx (.unsignedWord modulusWidth))
  (power : CWriteRef ctx (.unsignedWord modulusWidth)) (positive valid : CWriteRef ctx .bit)

/-- The exact trace charges actual runtime power followed by all three fixed comparisons. -/
lemma validation_pool_le
    (path : (validate (model := model) modulus base candidate zero one power positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power positive valid).resourcePool
      path ≤ validationEnvelope model modulusWidth candidateWidth := by
  unfold Circuit.resourcePool
  rw [nativeValidation_eventTrace, ResourcePool.ofList_append]
  exact add_le_add
    (Borrowed.into_pool_le modulus base candidate power path.1) le_rfl

/-- The actual serial duration preserves the complete power and comparison dependencies. -/
lemma validation_depth_le (duration : Resource.Event model → Nat)
    (path : (validate (model := model) modulus base candidate zero one power positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power positive valid).depth
      duration path ≤ validationDepthBound modulusWidth candidateWidth duration := by
  rcases path with ⟨powerPath, positivePath, returnPath, validPath⟩
  have powered := Borrowed.into_depth_le modulus base candidate power
    duration powerPath
  simp only [validate, validationChecks, Circuit.depth_seq, BitWord.bitWord_instruction_depth]
  unfold validationDepthBound
  simp only [validationEvents, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  change (Borrowed.into (model := model) modulus base candidate power).depth
      duration powerPath +
    (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordBinary .lessThan candidateWidth))) +
      (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordBinary .equal modulusWidth))) +
        duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.bit .and))))) ≤ _
  omega

/-- The original unit-duration allowance covers the direct power and all three checks. -/
lemma validation_unitDepth_le
    (path : (validate (model := model) modulus base candidate zero one power positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power positive valid).depth
      (fun _ => 1) path ≤ 7 + 6 * candidateWidth := by
  rw [nativeValidation_unitDepth]
  have powered := Borrowed.into_unitDepth_le modulus base candidate power path.1
  omega

private lemma checks_resident
    (path : (validationChecks (model := model) zero candidate (cellRead power) one
      positive valid).Path) :
    (validationChecks (model := model) zero candidate (cellRead power) one
      positive valid).peakResidentSpace path = ctx.residentSpace := by
  rcases path with ⟨positivePath, returnPath, validPath⟩
  simp only [validationChecks, Circuit.peakResidentSpace_seq, BitWord.instruction,
    Circuit.peakResidentSpace_classical, SpacePool.max_self]

private lemma checks_auxiliary
    (path : (validationChecks (model := model) zero candidate (cellRead power) one
      positive valid).Path) :
    (validationChecks (model := model) zero candidate (cellRead power) one
      positive valid).peakAuxiliarySpace path = ctx.auxiliarySpace := by
  rcases path with ⟨positivePath, returnPath, validPath⟩
  simp only [validationChecks, Circuit.peakAuxiliarySpace_seq, BitWord.instruction,
    Circuit.peakAuxiliarySpace_classical, SpacePool.max_self]

/-- The same power scratch is released before checks on existing caller cells. -/
lemma validation_resident_le
    (path : (validate (model := model) modulus base candidate zero one power positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power
      positive valid).peakResidentSpace path ≤
        ctx.residentSpace + Borrowed.scratch model.kind modulusWidth := by
  rcases path with ⟨powerPath, checksPath⟩
  change Circuit.peakResidentSpace
    ((Borrowed.into (model := model) modulus base candidate power).seq
    (validationChecks (model := model) zero candidate (cellRead power) one positive valid))
      (powerPath, checksPath) ≤ _
  rw [Circuit.peakResidentSpace_seq, checks_resident]
  exact SpacePool.max_le
    (Borrowed.into_space_le modulus base candidate power powerPath).1
    le_self_add

/-- Caller auxiliary roles remain intact and the fixed checks add no allocation. -/
lemma validation_auxiliary_le
    (path : (validate (model := model) modulus base candidate zero one power positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power
      positive valid).peakAuxiliarySpace path ≤
        ctx.auxiliarySpace + Borrowed.scratch model.kind modulusWidth := by
  rcases path with ⟨powerPath, checksPath⟩
  change Circuit.peakAuxiliarySpace
    ((Borrowed.into (model := model) modulus base candidate power).seq
    (validationChecks (model := model) zero candidate (cellRead power) one positive valid))
      (powerPath, checksPath) ≤ _
  rw [Circuit.peakAuxiliarySpace_seq, checks_auxiliary]
  exact SpacePool.max_le
    (Borrowed.into_space_le modulus base candidate power powerPath).2
    le_self_add

private lemma checks_size :
    (validationChecks (model := model) zero candidate (cellRead power) one positive valid).size =
      5 := by
  simp only [validationChecks, Circuit.circuit_seq_size, BitWord.instruction,
    Circuit.circuit_classical_size]

/-- Stored comparison syntax is charged in addition to every runtime exponent arm. -/
lemma validation_size :
    (validate (model := model) modulus base candidate zero one power positive valid).size =
      18 * candidateWidth + 15 := by
  rw [validate, Circuit.circuit_seq_size, Borrowed.into_size, checks_size]
  unfold Borrowed.codeSize
  omega

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
