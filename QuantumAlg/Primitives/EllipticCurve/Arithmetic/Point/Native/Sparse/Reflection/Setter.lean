/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.PlacedProgram
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Source.Word
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.WireBit
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem

/-! # Exact complete-frame setter law of the native pivot program, with arbitrary original flags -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseReflection.Physical
noncomputable section

open EncodedBit BinaryLabelEncoding GateSpec
open QuantumAlg.MAU.Addition

private def groupedTarget {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    EncodedBit.Word (subsystem within port).paddedEncoding width :=
  EncodedBit.Word.onProductLeft (restEncoding within port)
    (EncodedBit.Word.onProductRight .bool
      (EncodedBit.Word.onProductLeft .bool
        (Window.Query.Sparse.Source.Word.numericWord width)))

private lemma groupedTarget_set {width capacity : Nat} (within : width ≤ capacity)
    (port : WordPort) (flag helper : Bool) (input value : Fin (2 ^ width))
    (retained : Rest within port) :
    WindowLookup.resultSetConstant (groupedTarget within port) value
      ((flag, (input, helper)), retained) = ((flag, (value, helper)), retained) := by
  let word1 := EncodedBit.Word.onProductLeft .bool
    (Window.Query.Sparse.Source.Word.numericWord width)
  let word2 := EncodedBit.Word.onProductRight .bool word1
  have first := (EncodedBit.Word.resultSetConstant_onProductLeft .bool
    (Window.Query.Sparse.Source.Word.numericWord width) value input helper).trans
      (congrArg (fun word => (word, helper))
        (Window.Query.Sparse.Source.Word.numericWord_set width value input))
  have second := (EncodedBit.Word.resultSetConstant_onProductRight .bool word1 value
    (input, helper) flag).trans (congrArg (fun pair => (flag, pair)) first)
  exact (EncodedBit.Word.resultSetConstant_onProductLeft (restEncoding within port) word2 value
    (flag, (input, helper)) retained).trans
      (congrArg (fun core => (core, retained)) second)

/-- Actual field positions, with all higher capacity wires left outside the setter. -/
def targetWord {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    EncodedBit.Word (Frame.encoding capacity) width := ⟨port.fieldBit within⟩

private lemma placed_groupedTarget {width capacity : Nat} (within : width ≤ capacity)
    (port : WordPort) : (layout within port).placeWord (groupedTarget within port) =
      targetWord within port := by
  change EncodedBit.Word.mk _ = EncodedBit.Word.mk _
  congr 1
  funext index
  apply EncodedBit.eq_of_wire_eq
  have actual := EncodedBit.FullPlacement.ofWires_placeBit_wire
    (subsystem within port).paddedEncoding (Frame.encoding capacity)
    ((subsystem within port).paddedEncoding_surjective (source_total width))
    (Frame.encoding_surjective capacity) (subsystem within port).completedWires
    ((groupedTarget within port).bit index)
  exact actual.trans
    (((subsystem within port).completedWires_source (Gidney.wordBit width index).wire).trans
      (subsystem_word within port index))

private lemma grouped_reflection_setter {width capacity : Nat} (within : width ≤ capacity)
    (port : WordPort) (pivot : Fin (2 ^ width + 1)) (selected : Bool)
    (state : Gidney.Registers width × Rest within port) :
    (if selected then (Gidney.pivotOutput pivot state.1, state.2) else state) =
      WindowLookup.resultSetConstant (groupedTarget within port)
        (if selected then Nat.FixedWidth.pivotWordOutput pivot state.1.2.1 else state.1.2.1)
        state := by
  rcases state with ⟨⟨flag, input, helper⟩, retained⟩
  cases selected <;> rw [groupedTarget_set] <;> rfl

/-- The genuine native code is the original field setter on the complete original Frame. -/
lemma step_setter {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (positive : 0 < capacity) (pivot : Fin (2 ^ width + 1)) (state : Frame.Raw capacity) :
    step within port positive pivot state =
      WindowLookup.resultSetConstant (targetWord within port)
        (if (Call.Phase.Enable.flag capacity positive).get state then
          Nat.FixedWidth.pivotWordOutput pivot (port.fieldValue width state)
        else port.fieldValue width state) state := by
  apply (layout within port).grouping.injective
  rw [grouped_step, ← placed_groupedTarget, (layout within port).grouping_resultSetConstant,
    ← grouping_word within port state, ← grouped_reflection_setter]

/-- This same total native action is exactly a setter of the complete original capacity word. -/
lemma full_setter {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (positive : 0 < capacity) (pivot : Fin (2 ^ width + 1)) (state : Frame.Raw capacity) :
    step within port positive pivot state =
      WindowLookup.resultSetConstant (Window.Query.Sparse.Source.Word.fullTarget capacity port)
        (port.value (step within port positive pivot state)) state := by
  symm
  refine WindowLookup.resultSetConstant_eq_of_readouts (Frame.encoding_surjective capacity)
    (Window.Query.Sparse.Source.Word.fullTarget capacity port)
    (WordPort.bit_index_injective capacity port) _ state
    (step within port positive pivot state) ?_ ?_
  · intro index
    exact WordPort.bit_get capacity port index _
  · intro observed outside
    have actual := step_setter within port positive pivot state
    exact (congrArg observed.get actual).trans
      (WindowLookup.resultSetConstant_observed (targetWord within port) _ observed
        (fun index => outside (Frame.Field.index within index)) state)

/-- Full-capacity canonical X has the actual p-minus-one-minus-X value, with all high bits kept. -/
lemma full_target_value {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (positive : 0 < capacity) (pivot : Fin (2 ^ width + 1)) (state : Frame.Raw capacity)
    (canonical : (port.value state).val < pivot.val) :
    (port.value (step within port positive pivot state)).val =
      if (Call.Phase.Enable.flag capacity positive).get state then
        pivot.val - 1 - (port.value state).val else (port.value state).val := by
  have pivotBound : pivot.val ≤ 2 ^ width := by
    have bound := pivot.isLt
    omega
  have beforeBound : (port.value state).val < 2 ^ width := canonical.trans_le pivotBound
  have lowValue := Window.Query.Sparse.Source.Word.fieldValue_eq_full width port state beforeBound
  let value := if (Call.Phase.Enable.flag capacity positive).get state then
    Nat.FixedWidth.pivotWordOutput pivot (port.fieldValue width state)
    else port.fieldValue width state
  have afterLow : port.fieldValue width (step within port positive pivot state) = value :=
    target_word within port positive pivot state
  let enlarged : Fin (2 ^ capacity) :=
    ⟨value.val, value.isLt.trans_le (Nat.pow_le_pow_right (by decide) within)⟩
  have same : port.value (step within port positive pivot state) = enlarged := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    by_cases low : index.val < width
    · exact (Frame.Field.lowWord_testBit width
        (port.value (step within port positive pivot state)) ⟨index.val, low⟩).symm.trans
          (congrArg (fun word : Fin (2 ^ width) => word.val.testBit index.val) afterLow)
    · have above : width ≤ index.val := Nat.le_of_not_gt low
      let observed := port.bit capacity index
      have separate : ∀ selected, ((targetWord within port).bit selected).wire ≠
          observed.wire := by
        intro selected equal
        have positions := congrArg Fin.val (WordPort.bit_index_injective capacity port equal)
        change selected.val = index.val at positions
        have bounded := selected.isLt
        omega
      have actual := step_setter within port positive pivot state
      have retained := (WordPort.bit_get capacity port index _).symm.trans
        ((congrArg observed.get actual).trans
          ((WindowLookup.resultSetConstant_observed (targetWord within port) value observed
            separate state).trans (WordPort.bit_get capacity port index state)))
      have beforeZero := Nat.testBit_eq_false_of_lt
        (beforeBound.trans_le (Nat.pow_le_pow_right (by decide) above))
      have afterZero := Nat.testBit_eq_false_of_lt
        (value.isLt.trans_le (Nat.pow_le_pow_right (by decide) above))
      exact retained.trans (beforeZero.trans afterZero.symm)
  have lowCanonical : (port.fieldValue width state).val < pivot.val := by
    rw [lowValue]
    exact canonical
  have scalar := SparseReflection.controlled_pivot_value pivot
    ((Call.Phase.Enable.flag capacity positive).get state) (port.fieldValue width state)
    lowCanonical
  exact (congrArg Fin.val same).trans
    (scalar.trans (congrArg
      (fun before : Nat => if (Call.Phase.Enable.flag capacity positive).get state then
        pivot.val - 1 - before else before) lowValue))

end
end SparseReflection.Physical
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
