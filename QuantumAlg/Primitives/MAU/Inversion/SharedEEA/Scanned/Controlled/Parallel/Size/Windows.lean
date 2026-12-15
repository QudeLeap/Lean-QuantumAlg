/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Window
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Composition

/-! # Static syntax of the six actual arithmetic traversal stages -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit ArithmeticTemplate

private lemma traversal (width : Nat) (stage : Stage) :
    SizeBound (ArithmeticTemplate.program width stage) 4 1 :=
  (SelectionFrame.frame width).program_size_le_of_leaf_bound (QubitLayout.canonical _) .empty
    ((family width stage).callback (QubitLayout.canonical _) .empty) (tree width) 1
    (by decide) (by decide) (fun _ => (SizeBound.native_list _ _).enlarge_factor (by decide))

private lemma forward_stage (width : Nat) (stage : Stage) :
    SizeBound (ArithmeticTemplate.forwardProgram width stage) 4 2 :=
  SizeBound.seq ((SizeBound.native_gate _ _).enlarge_factor (by decide)) (traversal width stage)

private lemma reverse_stage (width : Nat) (stage : Stage) :
    SizeBound (ArithmeticTemplate.reverseProgram width stage) 8 3 :=
  (forward_stage width stage).dagger

private lemma signed_traversal (width : Nat) (kind : ArithmeticTop.Kind) :
    SizeBound (ArithmeticSigned.program width kind) 4 3 :=
  (SelectionFrame.frame width).program_size_le_of_leaf_bound (QubitLayout.canonical _) .empty
    (ArithmeticSigned.callback width kind) (tree width) 3 (by decide) (by decide)
    (fun _ => SizeBound.enlarge_factor
      (SizeBound.seq (SizeBound.native_list _ _) (SizeBound.native_list _ _)) (by decide))

private lemma signed_forward_stage (width : Nat) (kind : ArithmeticTop.Kind) :
    SizeBound (ArithmeticSigned.forwardProgram width kind) 4 4 :=
  SizeBound.seq ((SizeBound.native_gate _ _).enlarge_factor (by decide))
    (signed_traversal width kind)

private lemma signed_reverse_stage (width : Nat) (kind : ArithmeticTop.Kind) :
    SizeBound (ArithmeticSigned.reverseProgram width kind) 8 7 :=
  (signed_forward_stage width kind).dagger

private lemma low_stage (width : Nat) (stage : Stage) :
    SizeBound (ArithmeticWindow.stageProgram width stage) 8 7 := by
  cases stage with
  | descendingXor => exact (reverse_stage width .descendingXor).enlarge_overhead (by decide)
  | descendingUncompute =>
      exact (reverse_stage width .descendingUncompute).enlarge_overhead (by decide)
  | preXor =>
      exact SizeBound.enlarge_overhead
        ((forward_stage width .preXor).enlarge_factor (by decide)) (by decide)
  | carry =>
      exact SizeBound.enlarge_overhead
        ((forward_stage width .carry).enlarge_factor (by decide)) (by decide)
  | ascendingXor =>
      exact SizeBound.enlarge_overhead
        ((forward_stage width .ascendingXor).enlarge_factor (by decide)) (by decide)
  | finalXor =>
      exact SizeBound.enlarge_overhead
        ((forward_stage width .finalXor).enlarge_factor (by decide)) (by decide)

private lemma signed_stage (width : Nat) (stage : Stage) :
    SizeBound (ArithmeticSignedWindow.stageProgram width stage) 8 7 := by
  cases stage with
  | descendingXor => exact signed_reverse_stage width .pre
  | carry =>
      exact SizeBound.enlarge_overhead
        ((signed_forward_stage width .carry).enlarge_factor (by decide)) (by decide)
  | preXor => exact low_stage width .preXor
  | descendingUncompute => exact low_stage width .descendingUncompute
  | ascendingXor => exact low_stage width .ascendingXor
  | finalXor => exact low_stage width .finalXor

private lemma low_stages (width : Nat) (stages : List Stage) :
    SizeBound (ArithmeticWindow.stagesProgram width stages) 8 (8 * stages.length + 1) := by
  induction stages with
  | nil => exact Nat.le_refl 1
  | cons stage rest ih =>
      exact (SizeBound.seq (low_stage width stage) ih).enlarge_overhead (by
        simp only [List.length_cons]
        omega)

private lemma signed_stages (width : Nat) (stages : List Stage) :
    SizeBound (ArithmeticSignedWindow.stagesProgram width stages) 8 (8 * stages.length + 1) := by
  induction stages with
  | nil => exact Nat.le_refl 1
  | cons stage rest ih =>
      exact (SizeBound.seq (signed_stage width stage) ih).enlarge_overhead (by
        simp only [List.length_cons]
        omega)

/-- Each low or signed source window retains all six actual stored traversals. -/
lemma remainder_window_size (width : Nat) (signed : Bool) :
    SizeBound (RemainderWindow.program width signed) 8 49 := by
  cases signed
  · exact low_stages width ArithmeticWindow.stages
  · exact signed_stages width ArithmeticWindow.stages

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
