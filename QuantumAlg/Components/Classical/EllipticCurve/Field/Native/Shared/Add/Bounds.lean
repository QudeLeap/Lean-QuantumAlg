/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Resources
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-!
# Complete size, duration and workspace bounds for stored-modulus addition

Three operand and sum cells coexist with the quotient/remainder pair.
The caller's modulus remains in its original context. All five instructions,
the fixed fold, and every workspace constructor count toward static size.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace Modular.Reduce.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The three persistent arithmetic cells coexist with the full division pair. -/
def sharedAddScratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((additionShapes width).map SpacePool.ofShape).sum +
    SpacePool.ofShape (divisionShape (width + 1) width)

/-- The stored syntax includes three scopes, the three-step fold and the scoped reduction. -/
lemma sharedAddIntoWord_size (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (addIntoWord (model := model) left right modulus output).size = 15 := rfl

private lemma add_body_duration (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : AddScratch ctx width) (output : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (addBody (model := model) left right modulus scratch output).Path) :
    (addBody (model := model) left right modulus scratch output).depth duration path =
      (((addBody (model := model) left right modulus scratch output).eventTrace path).map
        duration).sum := by
  have prefixDepth := Circuit.forRange_duration_eventTrace 3
    (additionStage (model := model) left right scratch) duration (by
      intro index selected
      fin_cases index
      all_goals
        exact (BitWord.bitWord_instruction_depth (execution := model) _ duration selected).trans
          ((congrArg (fun events => (events.map duration).sum)
            (BitWord.bitWord_instruction_eventTrace (execution := model) _ selected)).trans
              (Nat.add_zero _)).symm) path.1
  have reductionDepth := (reduceWord_durationDepth (.first (reductionRead scratch.sum))
    modulus output duration path.2).trans
      (congrArg (fun events => (events.map duration).sum)
        (reduceWord_eventTrace (.first (reductionRead scratch.sum)) modulus output path.2).symm)
  change _ + _ = (List.map duration (_ ++ _)).sum
  rw [List.map_append, List.sum_append]
  exact congrArg₂ Nat.add prefixDepth reductionDepth

/-- Every selected duration comes from the five actual native events, in execution order. -/
lemma sharedAddIntoWord_durationDepth (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (addIntoWord (model := model) left right modulus output).Path) :
    (addIntoWord (model := model) left right modulus output).depth duration path =
      ((addTrace model width).map duration).sum := by
  have actual := withCellsFrom_property (Transport.id ctx) (additionShapes width)
    (fun cells _ transport _ => addBody (transport.liftInput left) (transport.liftInput right)
      (transport.liftInput modulus) (additionScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun _ _ _ _ selected => add_body_duration _ _ _ _ _ duration selected) path
  exact actual.trans (congrArg (fun events => (events.map duration).sum)
    (sharedAddIntoWord_eventTrace left right modulus output path))

private lemma add_body_resident (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : AddScratch ctx width) (output : CWriteRef ctx (.unsignedWord width))
    (path : (addBody (model := model) left right modulus scratch output).Path) :
    (addBody (model := model) left right modulus scratch output).peakResidentSpace path ≤
      SpacePool.ofShape (divisionShape (width + 1) width) + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · apply (Circuit.forRange_resident_le 3 (additionStage left right scratch)
      ctx.residentSpace le_rfl ?_ path.1).trans le_add_self
    intro index selected
    fin_cases index <;> exact (Circuit.peakResidentSpace_classical _ selected).le
  · exact (reduceWord_resident _ _ _ path.2).le

private lemma add_body_auxiliary (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : AddScratch ctx width) (output : CWriteRef ctx (.unsignedWord width))
    (path : (addBody (model := model) left right modulus scratch output).Path) :
    (addBody (model := model) left right modulus scratch output).peakAuxiliarySpace path ≤
      SpacePool.ofShape (divisionShape (width + 1) width) + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · apply (Circuit.forRange_auxiliary_le 3 (additionStage left right scratch)
      ctx.auxiliarySpace le_rfl ?_ path.1).trans le_add_self
    intro index selected
    fin_cases index <;> exact (Circuit.peakAuxiliarySpace_classical _ selected).le
  · exact (reduceWord_auxiliary _ _ _ path.2).le

/-- The resident peak retains every caller entry and all simultaneously live scratch. -/
lemma sharedAddIntoWord_resident (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (addIntoWord (model := model) left right modulus output).Path) :
    (addIntoWord (model := model) left right modulus output).peakResidentSpace path ≤
      sharedAddScratchSpace model.kind width + ctx.residentSpace :=
  withCellsFrom_resident_le (Transport.id ctx) (additionShapes width)
    (fun cells _ transport _ => addBody (transport.liftInput left) (transport.liftInput right)
      (transport.liftInput modulus) (additionScratch cells) (transport.liftWrite output))
    (SpacePool.ofShape (divisionShape (width + 1) width))
    (fun _ _ _ _ selected => add_body_resident _ _ _ _ _ selected) path

/-- Auxiliary accounting includes the same live scratch and preserves every caller role. -/
lemma sharedAddIntoWord_auxiliary (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (addIntoWord (model := model) left right modulus output).Path) :
    (addIntoWord (model := model) left right modulus output).peakAuxiliarySpace path ≤
      sharedAddScratchSpace model.kind width + ctx.auxiliarySpace :=
  withCellsFrom_auxiliary_le (Transport.id ctx) (additionShapes width)
    (fun cells _ transport _ => addBody (transport.liftInput left) (transport.liftInput right)
      (transport.liftInput modulus) (additionScratch cells) (transport.liftWrite output))
    (SpacePool.ofShape (divisionShape (width + 1) width))
    (fun _ _ _ _ selected => add_body_auxiliary _ _ _ _ _ selected) path

/-- Shared-modulus addition adds at most five widened words and one carry bit. -/
lemma sharedAddScratchSpace_classicalBits (kind : ProblemKind) (width : Nat) :
    sharedAddScratchSpace kind width .classicalBits = 5 * width + 6 := by
  simp [sharedAddScratchSpace, additionShapes, divisionShape, SpacePool.ofShape, CShape.bitWidth]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
