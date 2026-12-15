/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.Placement
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.NativeWord

/-!
# Paid controlled pivot reflection on the original complete point frame

The only target word is the chosen actual payload. The same real E controls
the native pivot with original lowering as dirty work. Reduction and latch
are arbitrary original bits; every original complement system is retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseReflection.Physical
noncomputable section

open EncodedBit BinaryLabelEncoding GateSpec
open QuantumAlg.MAU.Addition

variable {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (positive : 0 < capacity)

/-- The original digit enable remains a genuine retained physical bit. -/
def control : EncodedBit (restEncoding within port) :=
  retained within port (Call.Phase.Enable.flag capacity positive)
    (enable_outside within port positive)

/-- Original lowering is restored, independently of its arbitrary initial value. -/
def work : EncodedBit (restEncoding within port) :=
  retained within port (arithmeticFlag capacity 2) (lowering_outside within port)

lemma control_work_ne : (control within port positive).wire ≠ (work within port).wire :=
  retained_ne within port _ _ (enable_outside within port positive)
    (lowering_outside within port) (Call.Phase.Enable.arithmeticFlag_ne capacity positive 2)

variable (pivot : Fin (2 ^ width + 1))

/-- The same original complete point systems support the literal paid reflection. -/
def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  (layout within port).place
    (SparseReflection.program (restEncoding within port) width pivot
      (control within port positive) (work within port) (control_work_ne within port positive))

def step : Frame.Raw capacity → Frame.Raw capacity :=
  (layout within port).step
    (stepList (SparseReflection.gates (restEncoding within port) width pivot
      (control within port positive) (work within port) (control_work_ne within port positive)))

lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (program within port positive pivot)
      environment (step within port positive pivot) :=
  (layout within port).place_realizes
    (realizesList (QubitLayout.canonical _) .empty _ environment)

/-- Complete grouped output, with no zero flag or helper assumption anywhere in its input. -/
lemma grouped_step (state : Frame.Raw capacity) :
    (layout within port).grouping (step within port positive pivot state) =
      if (Call.Phase.Enable.flag capacity positive).get state then
        (Gidney.pivotOutput pivot ((layout within port).grouping state).1,
          ((layout within port).grouping state).2) else (layout within port).grouping state := by
  change (layout within port).grouping ((layout within port).grouping.symm _) = _
  rw [Equiv.apply_symm_apply, SparseReflection.gates_step]
  rw [control, retained_get]

lemma grouped_retained (state : Frame.Raw capacity) :
    ((layout within port).grouping (step within port positive pivot state)).2 =
      ((layout within port).grouping state).2 := by
  rw [grouped_step]
  split <;> rfl

/-- The actual low field word has the selected pivot action; all high bits remain retained. -/
lemma target_word (state : Frame.Raw capacity) :
    port.fieldValue width (step within port positive pivot state) =
      if (Call.Phase.Enable.flag capacity positive).get state then
        Nat.FixedWidth.pivotWordOutput pivot (port.fieldValue width state)
      else port.fieldValue width state := by
  have actual := congrArg
    (fun pair : Gidney.Registers width × Rest within port => pair.1.2.1)
    (grouped_step within port positive pivot state)
  simpa only [apply_ite, Gidney.pivotOutput, grouping_word] using actual

/-- Physical canonical X is changed to p-minus-one-minus-X, under the original E only. -/
lemma target_value (state : Frame.Raw capacity)
    (canonical : (port.fieldValue width state).val < pivot.val) :
    (port.fieldValue width (step within port positive pivot state)).val =
      if (Call.Phase.Enable.flag capacity positive).get state then
        pivot.val - 1 - (port.fieldValue width state).val else (port.fieldValue width state).val :=
  (congrArg Fin.val (target_word within port positive pivot state)).trans
    (SparseReflection.controlled_pivot_value pivot
      ((Call.Phase.Enable.flag capacity positive).get state)
      (port.fieldValue width state) canonical)

/-- The whole binary Frame, with dirty high bits and flags allowed, is identity when E is false. -/
lemma inactive (state : Frame.Raw capacity)
    (disabled : (Call.Phase.Enable.flag capacity positive).get state = false) :
    step within port positive pivot state = state := by
  apply (layout within port).grouping.injective
  rw [grouped_step, disabled]
  rfl

/-- Unselected high bits, words, selectors, pool and history have their original reads. -/
lemma preserves_other (state : Frame.Raw capacity) (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within port).wires) :
    observed.get (step within port positive pivot state) = observed.get state :=
  (retained_get within port observed outside _).symm.trans
    ((congrArg (retained within port observed outside).get
      (grouped_retained within port positive pivot state)).trans
        (retained_get within port observed outside state))

/-- Placement preserves actual chronological events, including all dirty-work restoration. -/
lemma eventTrace : (program within port positive pivot).eventTrace =
    (SparseReflection.program (restEncoding within port) width pivot
      (control within port positive) (work within port)
      (control_work_ne within port positive)).eventTrace :=
  (layout within port).place_eventTrace _

/-- The same certified physical map carries every ordered argument of the original native list. -/
lemma nativeWord : (program within port positive pivot).nativeWord =
    (SparseReflection.program (restEncoding within port) width pivot
      (control within port positive) (work within port)
      (control_work_ne within port positive)).nativeWord.map
        (NativeInstruction.relabel (layout within port).nativeAddressMap) :=
  (layout within port).place_nativeWord _

end
end SparseReflection.Physical
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
