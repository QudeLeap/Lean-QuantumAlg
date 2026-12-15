/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Complete static size of the three-cell point scan

The comparison, both conditional arms, complete point addition, and scalar
increment are stored once. The loop count affects execution but does not
replicate that body. All three lexical cells and the final output packing count.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

private lemma comparisonBody_size (left right : CInputRef ctx (PointShape width))
    (scratch : PointEquality.Native.Scratch ctx width) (output : CWriteRef ctx .bit) :
    (PointEquality.Native.core (model := model) left right scratch output).size = 17 := rfl

private lemma comparison_size (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx .bit) :
    (PointEquality.Native.compareInto (model := model) left right output).size = 22 := by
  exact withCells_size ctx (PointEquality.Native.scratchShapes width)
    (fun cells _ transport _ => PointEquality.Native.core (model := model)
      (transport.liftInput left) (transport.liftInput right)
      (PointEquality.Native.scratchOfCells cells) (transport.liftWrite output))
    17 (fun cells _ transport _ => comparisonBody_size (transport.liftInput left)
      (transport.liftInput right) (PointEquality.Native.scratchOfCells cells)
      (transport.liftWrite output))

/-- One word loader, a Boolean clear, infinity initialization, and two sequences are stored. -/
lemma initialization_size (scratch : Scratch ctx width capacity) :
    (initialization (model := model) scratch).size = 4 * capacity + 10 := by
  change 1 + (ConstantWord.circuit (model := model) scratch.counter 0).size + (1 + 1 + 6) = _
  rw [ConstantWord.constantWord_size]
  omega

/-- Complete point addition and one scalar increment include their real sequencing node. -/
lemma advance_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) :
    (advance (model := model) modulus curveA generator scratch).size = 601 := by
  change 1 + (Add.Native.Runtime.addInto (model := model) modulus curveA
    (read scratch.current) generator scratch.current).size + 1 = _
  rw [Add.Native.Runtime.runtimeAddInto_size]

/-- The comparison and both stored alternatives count before any runtime match is known. -/
lemma search_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    (search (model := model) modulus curveA generator target scratch).size = 626 := by
  change 1 + (PointEquality.Native.compareInto (model := model) (read scratch.current) target
    scratch.found).size + (1 + 1 + (advance modulus curveA generator scratch).size) = _
  rw [comparison_size, advance_size]

/-- The outer match latch retains identity and the complete search body in the syntax. -/
lemma round_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    (round (model := model) modulus curveA generator target scratch).size = 628 := by
  change 1 + 1 + (search (model := model) modulus curveA generator target scratch).size = _
  rw [search_size]

/-- Fixed iteration stores its round once, independently of the public scan bound. -/
lemma loop_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    (loop (model := model) modulus curveA generator target scratch).size = 629 := by
  change 1 + (round (model := model) modulus curveA generator target scratch).size = _
  rw [round_size]

/-- Initialization, the stored loop, and output packing retain both outer sequence nodes. -/
lemma body_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    (body (model := model) modulus curveA generator target scratch output).size =
      4 * capacity + 642 + (if outputWidth = capacity then 0 else 3) := by
  change 1 + (initialization (model := model) scratch).size +
    (1 + (loop (model := model) modulus curveA generator target scratch).size +
      (Finish.into (read scratch.found) (read scratch.counter) output).size) = _
  rw [initialization_size, loop_size, Finish.into_size]
  split_ifs <;> omega

/-- The complete allocated scan has a width-parametric static size with three lexical cells. -/
lemma into_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    (into (model := model) capacity modulus curveA generator target output).size =
      4 * capacity + 645 + (if outputWidth = capacity then 0 else 3) := by
  have actual := withCells_size ctx (scratchShapes width capacity)
    (fun cells _ transport _ => body (model := model) (transport.liftWrite modulus)
      (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
      (scratchOfCells cells) (transport.liftWrite output))
    (4 * capacity + 642 + (if outputWidth = capacity then 0 else 3))
    (fun cells _ transport _ => body_size (transport.liftWrite modulus)
      (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
      (scratchOfCells cells) (transport.liftWrite output))
  exact actual.trans (by simp only [scratchShapes, List.length_cons, List.length_nil]; omega)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
