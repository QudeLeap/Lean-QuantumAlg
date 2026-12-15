/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Resources
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-!
# Complete size, duration and workspace bounds for stored-modulus subtraction

Four arithmetic cells coexist with the full quotient/remainder pair.
The existing modulus is shared by augmentation and reduction. Static size
includes all six native instructions, their sequence nodes and all scopes.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace Modular.Reduce.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Four persistent arithmetic temporaries coexist with the full division pair. -/
def sharedSubScratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((subShapes width).map SpacePool.ofShape).sum +
    SpacePool.ofShape (divisionShape (width + 1) width)

/-- Four arithmetic scopes, the four-step fold and the scoped reduction all count. -/
lemma sharedSubIntoWord_size (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (subIntoWord (model := model) left right modulus output).size = 18 := rfl

private lemma sub_body_duration (left right : CInputRef ctx (.unsignedWord width))
    (scratch : SubScratch ctx width) (output : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (subBody (model := model) left right scratch output).Path) :
    (subBody (model := model) left right scratch output).depth duration path =
      (((subBody (model := model) left right scratch output).eventTrace path).map
        duration).sum := by
  have prefixDepth := Circuit.forRange_duration_eventTrace 4
    (subStage (model := model) left right scratch) duration (by
      intro index selected
      fin_cases index
      all_goals
        exact (BitWord.bitWord_instruction_depth (execution := model) _ duration selected).trans
          ((congrArg (fun events => (events.map duration).sum)
            (BitWord.bitWord_instruction_eventTrace (execution := model) _ selected)).trans
              (Nat.add_zero _)).symm) path.1
  have reductionDepth := (reduceWord_durationDepth (.first (reductionRead scratch.difference))
    (reductionRead scratch.modulus) output duration path.2).trans
      (congrArg (fun events => (events.map duration).sum)
        (reduceWord_eventTrace (.first (reductionRead scratch.difference))
          (reductionRead scratch.modulus) output path.2).symm)
  change _ + _ = (List.map duration (_ ++ _)).sum
  rw [List.map_append, List.sum_append]
  exact congrArg₂ Nat.add prefixDepth reductionDepth

/-- Every selected duration is the sum of the six native operations in their real order. -/
lemma sharedSubIntoWord_durationDepth (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (subIntoWord (model := model) left right modulus output).Path) :
    (subIntoWord (model := model) left right modulus output).depth duration path =
      ((subTrace model width).map duration).sum := by
  have actual := withCellsFrom_property (Transport.id ctx) (subShapes width)
    (fun cells _ transport _ => subBody (transport.liftInput left) (transport.liftInput right)
      (subScratch cells (transport.liftWrite modulus)) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun _ _ _ _ selected => sub_body_duration _ _ _ _ duration selected) path
  exact actual.trans (congrArg (fun events => (events.map duration).sum)
    (sharedSubIntoWord_eventTrace left right modulus output path))

private lemma sub_body_resident (left right : CInputRef ctx (.unsignedWord width))
    (scratch : SubScratch ctx width) (output : CWriteRef ctx (.unsignedWord width))
    (path : (subBody (model := model) left right scratch output).Path) :
    (subBody (model := model) left right scratch output).peakResidentSpace path ≤
      SpacePool.ofShape (divisionShape (width + 1) width) + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · apply (Circuit.forRange_resident_le 4 (subStage left right scratch)
      ctx.residentSpace le_rfl ?_ path.1).trans le_add_self
    intro index selected
    fin_cases index <;> exact (Circuit.peakResidentSpace_classical _ selected).le
  · exact (reduceWord_resident _ _ _ path.2).le

private lemma sub_body_auxiliary (left right : CInputRef ctx (.unsignedWord width))
    (scratch : SubScratch ctx width) (output : CWriteRef ctx (.unsignedWord width))
    (path : (subBody (model := model) left right scratch output).Path) :
    (subBody (model := model) left right scratch output).peakAuxiliarySpace path ≤
      SpacePool.ofShape (divisionShape (width + 1) width) + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · apply (Circuit.forRange_auxiliary_le 4 (subStage left right scratch)
      ctx.auxiliarySpace le_rfl ?_ path.1).trans le_add_self
    intro index selected
    fin_cases index <;> exact (Circuit.peakAuxiliarySpace_classical _ selected).le
  · exact (reduceWord_auxiliary _ _ _ path.2).le

/-- All persistent arithmetic cells remain charged while division scratch is live. -/
lemma sharedSubIntoWord_resident (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (subIntoWord (model := model) left right modulus output).Path) :
    (subIntoWord (model := model) left right modulus output).peakResidentSpace path ≤
      sharedSubScratchSpace model.kind width + ctx.residentSpace :=
  withCellsFrom_resident_le (Transport.id ctx) (subShapes width)
    (fun cells _ transport _ => subBody (transport.liftInput left) (transport.liftInput right)
      (subScratch cells (transport.liftWrite modulus)) (transport.liftWrite output))
    (SpacePool.ofShape (divisionShape (width + 1) width))
    (fun _ _ _ _ selected => sub_body_resident _ _ _ _ selected) path

/-- Auxiliary accounting retains all caller roles and the same complete live scratch. -/
lemma sharedSubIntoWord_auxiliary (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (subIntoWord (model := model) left right modulus output).Path) :
    (subIntoWord (model := model) left right modulus output).peakAuxiliarySpace path ≤
      sharedSubScratchSpace model.kind width + ctx.auxiliarySpace :=
  withCellsFrom_auxiliary_le (Transport.id ctx) (subShapes width)
    (fun cells _ transport _ => subBody (transport.liftInput left) (transport.liftInput right)
      (subScratch cells (transport.liftWrite modulus)) (transport.liftWrite output))
    (SpacePool.ofShape (divisionShape (width + 1) width))
    (fun _ _ _ _ selected => sub_body_auxiliary _ _ _ _ selected) path

/-- Six widened words and two flags bound the additional classical capacity. -/
lemma sharedSubScratchSpace_classicalBits (kind : ProblemKind) (width : Nat) :
    sharedSubScratchSpace kind width .classicalBits = 6 * width + 8 := by
  simp [sharedSubScratchSpace, subShapes, divisionShape, SpacePool.ofShape, CShape.bitWidth]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
