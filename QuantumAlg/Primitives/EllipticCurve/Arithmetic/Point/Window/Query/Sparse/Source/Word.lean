/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set
import all QuantumAlg.Components.Encoded.BitGates.Word.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Columns
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Word
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.WireBit
import all QuantumAlg.Components.Encoded.BitGates.Word.Product.Right

/-! # Actual complete-frame native arithmetic as an original field-word setter. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Source.Word
noncomputable section
open EncodedBit BinaryLabelEncoding

private def numericWord (width : Nat) : EncodedBit.Word (.finIdentity width) width :=
  ⟨fun index => BinaryLabelEncoding.finIdentityBit width
    (WireAddress.littleEndianWire index)⟩

private lemma numericWord_get (width : Nat) (index : Fin width) (state : Fin (2 ^ width)) :
    ((numericWord width).bit index).get state = state.val.testBit index.val := by
  change state.val.testBit (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

private lemma numericWord_distinct (width : Nat) :
    Function.Injective fun index => ((numericWord width).bit index).wire := by
  intro left right same
  apply Fin.ext
  have positions := congrArg Fin.val same
  change width - 1 - left.val = width - 1 - right.val at positions
  have first := left.isLt
  have second := right.isLt
  omega

private lemma numericWord_set (width : Nat) (value state : Fin (2 ^ width)) :
    EncodedBit.WindowLookup.resultSetConstant (numericWord width) value state = value := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (numericWord_get width index _).symm.trans
    (EncodedBit.WindowLookup.resultSetConstant_get (numericWord width)
      (numericWord_distinct width) value state index)

private def groupedTarget {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) :
    EncodedBit.Word (Placement.arithmeticEncoding within ports) fieldWidth :=
  EncodedBit.Word.onProductLeft
    (.prod (.finIdentity fieldWidth) (Placement.restEncoding within ports))
    (EncodedBit.Word.onProductLeft (.prod .bool .bool)
      (EncodedBit.Word.onProductLeft .bool
        (EncodedBit.Word.onProductRight (.finIdentity fieldWidth) (numericWord fieldWidth))))

private lemma groupedTarget_set {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (source target value third : Fin (2 ^ fieldWidth))
    (reduction latch lowering : Bool) (retained : Placement.Rest within ports) :
    EncodedBit.WindowLookup.resultSetConstant (groupedTarget within ports) value
        ((((source, target), reduction), (latch, lowering)), (third, retained)) =
      ((((source, value), reduction), (latch, lowering)), (third, retained)) := by
  let word1 := EncodedBit.Word.onProductRight (.finIdentity fieldWidth)
    (numericWord fieldWidth)
  let word2 := EncodedBit.Word.onProductLeft .bool word1
  let word3 := EncodedBit.Word.onProductLeft (.prod .bool .bool) word2
  have first := (EncodedBit.Word.resultSetConstant_onProductRight (.finIdentity fieldWidth)
    (numericWord fieldWidth) value target source).trans
      (congrArg (fun word => (source, word)) (numericWord_set fieldWidth value target))
  have second := (EncodedBit.Word.resultSetConstant_onProductLeft .bool word1 value
    (source, target) reduction).trans (congrArg (fun pair => (pair, reduction)) first)
  have thirdAction := (EncodedBit.Word.resultSetConstant_onProductLeft (.prod .bool .bool)
    word2 value ((source, target), reduction) (latch, lowering)).trans
      (congrArg (fun core => (core, (latch, lowering))) second)
  exact (EncodedBit.Word.resultSetConstant_onProductLeft
    (.prod (.finIdentity fieldWidth) (Placement.restEncoding within ports)) word3 value
    (((source, target), reduction), (latch, lowering)) (third, retained)).trans
      (congrArg (fun core => (core, (third, retained))) thirdAction)

/-- The original assigned field bits on the complete physical frame. -/
def fieldTarget {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit.Word (Frame.encoding capacity) fieldWidth :=
  ⟨fun index => ports.target.fieldBit within index⟩

private lemma placed_groupedTarget {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) :
    (Placement.layout within ports).placeWord (groupedTarget within ports) =
      fieldTarget within ports := by
  change (EncodedBit.Word.mk _) = EncodedBit.Word.mk _
  congr 1
  funext index
  apply EncodedBit.eq_of_wire_eq
  exact (EncodedBit.FullPlacement.ofWires_placeBit_wire _ _
    (Placement.arithmetic_total within ports) (Frame.encoding_surjective capacity)
    (Placement.completeWires within ports) (Placement.targetBit within ports index)).trans
      (Placement.completeWires_target within ports index)


private lemma arithmeticState_reconstruct (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false) :
    let grouped := (Placement.layout within ports).grouping state
    arithmeticState params within ports grouped.1.1.1.1 grouped.1.1.1.2
      grouped.2.1 grouped.2.2 = state := by
  have reduction := (Placement.arithmeticFlagPort_get within ports 0 state).trans (clean 0)
  have latch := (Placement.arithmeticFlagPort_get within ports 1 state).trans (clean 1)
  have lowering := (Placement.arithmeticFlagPort_get within ports 2 state).trans (clean 2)
  apply (Placement.layout within ports).grouping.injective
  refine (arithmeticState_grouping params within ports
    ((Placement.layout within ports).grouping state).1.1.1.1
    ((Placement.layout within ports).grouping state).1.1.1.2
    ((Placement.layout within ports).grouping state).2.1
    ((Placement.layout within ports).grouping state).2.2).trans ?_
  change ((Placement.layout within ports).grouping state).1.1.2 = false at reduction
  change ((Placement.layout within ports).grouping state).1.2.1 = false at latch
  change ((Placement.layout within ports).grouping state).1.2.2 = false at lowering
  generalize (Placement.layout within ports).grouping state = grouped at *
  rcases grouped with ⟨⟨⟨⟨source, target⟩, red⟩, lat, low⟩, third, saved⟩
  dsimp only at reduction latch lowering ⊢
  rw [reduction, latch, lowering]
  rfl

/-- The actual native ordinary instruction is exactly its original field update. -/
lemma ordinary_low_setter (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      (enable params within ports).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within ports).grouping state
      (enable params within ports).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    let grouped := (Placement.layout within ports).grouping state
    ordinaryStep params within ports state =
      EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports)
        (if (enable params within ports).get grouped.2 then
          Arithmetic.Sparse.ModularAddition.modularSumWord params
            grouped.1.1.1.1 grouped.1.1.1.2 else grouped.1.1.1.2) state := by
  let grouped := (Placement.layout within ports).grouping state
  let value := if (enable params within ports).get grouped.2 then
    Arithmetic.Sparse.ModularAddition.modularSumWord params grouped.1.1.1.1 grouped.1.1.1.2
    else grouped.1.1.1.2
  have rebuilt := arithmeticState_reconstruct params within ports state clean
  have action : ordinaryStep params within ports state =
      arithmeticState params within ports grouped.1.1.1.1 value grouped.2.1 grouped.2.2 :=
    (congrArg (ordinaryStep params within ports) rebuilt).symm.trans
      (ordinary_label params within ports grouped.1.1.1.1 grouped.1.1.1.2
        grouped.2.1 grouped.2.2 sourceCanonical targetCanonical)
  have setting : EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports) value
      state = arithmeticState params within ports grouped.1.1.1.1 value
        grouped.2.1 grouped.2.2 := by
    refine (congrArg
      (EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports) value)
      rebuilt.symm).trans ?_
    apply (Placement.layout within ports).grouping.injective
    let initial := arithmeticState params within ports grouped.1.1.1.1 grouped.1.1.1.2
      grouped.2.1 grouped.2.2
    have located := congrArg (fun word : EncodedBit.Word (Frame.encoding capacity)
      (Arithmetic.Sparse.width params) => (Placement.layout within ports).grouping
        (EncodedBit.WindowLookup.resultSetConstant word value initial))
      (placed_groupedTarget within ports)
    have lifted := (Placement.layout within ports).grouping_resultSetConstant
      (groupedTarget within ports) value initial
    have initialGrouping := arithmeticState_grouping params within ports grouped.1.1.1.1
      grouped.1.1.1.2 grouped.2.1 grouped.2.2
    have nextGrouping := arithmeticState_grouping params within ports grouped.1.1.1.1
      value grouped.2.1 grouped.2.2
    exact located.symm.trans (lifted.trans
      ((congrArg (EncodedBit.WindowLookup.resultSetConstant (groupedTarget within ports) value)
        initialGrouping).trans
        ((groupedTarget_set within ports grouped.1.1.1.1 grouped.1.1.1.2 value grouped.2.1
          false false false grouped.2.2).trans nextGrouping.symm)))
  exact action.trans setting.symm


/-- The complete assigned physical target word at the original capacity. -/
def fullTarget (capacity : Nat) (port : WordPort) :
    EncodedBit.Word (Frame.encoding capacity) capacity := ⟨port.bit capacity⟩

/-- The true native ordinary word retains every coordinate outside its complete target. -/
lemma ordinary_full_setter (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      (enable params within ports).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within ports).grouping state
      (enable params within ports).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    ordinaryStep params within ports state =
      EncodedBit.WindowLookup.resultSetConstant (fullTarget capacity ports.target)
        (ports.target.value (ordinaryStep params within ports state)) state := by
  symm
  refine EncodedBit.WindowLookup.resultSetConstant_eq_of_readouts
    (Frame.encoding_surjective capacity) (fullTarget capacity ports.target)
    (WordPort.bit_index_injective capacity ports.target) _ state
    (ordinaryStep params within ports state) ?_ ?_
  · intro index
    exact WordPort.bit_get capacity ports.target index _
  · intro observed outside
    let grouped := (Placement.layout within ports).grouping state
    let value := if (enable params within ports).get grouped.2 then
      Arithmetic.Sparse.ModularAddition.modularSumWord params grouped.1.1.1.1 grouped.1.1.1.2
      else grouped.1.1.1.2
    have actual : ordinaryStep params within ports state =
        EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports) value state :=
      ordinary_low_setter params within ports state clean sourceCanonical targetCanonical
    exact (congrArg observed.get actual).trans
      (EncodedBit.WindowLookup.resultSetConstant_observed (fieldTarget within ports) value
        observed (fun index => outside (Frame.Field.index within index)) state)


private lemma fieldValue_eq_full {capacity : Nat} (width : Nat) (port : WordPort)
    (state : Frame.Raw capacity) (bounded : (port.value state).val < 2 ^ width) :
    (port.fieldValue width state).val = (port.value state).val := by
  have same : port.fieldValue width state =
      (⟨(port.value state).val, bounded⟩ : Fin (2 ^ width)) := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    exact Frame.Field.lowWord_testBit width (port.value state) index
  exact congrArg Fin.val same

/-- A selected native step with the specified grouped sum determines the full target word.
The bounded input makes the unchanged bits above the arithmetic width zero. -/
private lemma target_value_of_active_step (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (step : Frame.Raw capacity → Frame.Raw capacity) (active : Bool) (selected : active = true)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : (ports.target.value state).val < Arithmetic.Sparse.modulus params)
    (label : let grouped := (Placement.layout within ports).grouping state
      (active = true → Arithmetic.Sparse.Canonical params grouped.1.1.1.1) →
      (active = true → Arithmetic.Sparse.Canonical params grouped.1.1.1.2) →
      step (arithmeticState params within ports grouped.1.1.1.1 grouped.1.1.1.2
        grouped.2.1 grouped.2.2) =
        arithmeticState params within ports grouped.1.1.1.1
          (if active then Arithmetic.Sparse.ModularAddition.modularSumWord params
            grouped.1.1.1.1 grouped.1.1.1.2 else grouped.1.1.1.2) grouped.2.1 grouped.2.2) :
    let grouped := (Placement.layout within ports).grouping state
    (ports.target.value (step state)).val =
      (Arithmetic.Sparse.ModularAddition.modularSumWord params
        grouped.1.1.1.1 grouped.1.1.1.2).val := by
  let grouped := (Placement.layout within ports).grouping state
  let value := Arithmetic.Sparse.ModularAddition.modularSumWord params
    grouped.1.1.1.1 grouped.1.1.1.2
  have targetBound := targetCanonical.trans (Arithmetic.Sparse.modulus_lt_capacity params)
  have targetValue := (congrArg Fin.val (Placement.grouping_target within ports state)).trans
    (fieldValue_eq_full (Arithmetic.Sparse.width params) ports.target state targetBound)
  have targetLow : Arithmetic.Sparse.Canonical params grouped.1.1.1.2 :=
    lt_of_eq_of_lt targetValue targetCanonical
  have rebuilt := arithmeticState_reconstruct params within ports state clean
  have actual : step state =
      arithmeticState params within ports grouped.1.1.1.1 value grouped.2.1 grouped.2.2 :=
    (congrArg step rebuilt).symm.trans
      ((label (fun _ => sourceCanonical) (fun _ => targetLow)).trans
        (congrArg (fun target : Arithmetic.Sparse.Word params =>
          arithmeticState params within ports grouped.1.1.1.1 target grouped.2.1 grouped.2.2)
          (ite_eq_left selected)))
  have afterGrouping := (congrArg (Placement.layout within ports).grouping actual).trans
    (arithmeticState_grouping params within ports grouped.1.1.1.1 value grouped.2.1 grouped.2.2)
  have afterLow : ports.target.fieldValue (Arithmetic.Sparse.width params)
      (step state) = value :=
    (Placement.grouping_target within ports _).symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.1.1.2) afterGrouping)
  let enlarged : Fin (2 ^ capacity) := ⟨value.val,
    value.isLt.trans_le (Nat.pow_le_pow_right (by decide) within)⟩
  have same : ports.target.value (step state) = enlarged := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    by_cases low : index.val < Arithmetic.Sparse.width params
    · exact (Frame.Field.lowWord_testBit (Arithmetic.Sparse.width params)
        (ports.target.value (step state)) ⟨index.val, low⟩).symm.trans
        (congrArg (fun word : Fin (2 ^ Arithmetic.Sparse.width params) =>
          word.val.testBit index.val) afterLow)
    · have above : Arithmetic.Sparse.width params ≤ index.val := Nat.le_of_not_gt low
      let reading := fun point : Frame.Raw capacity => (ports.target.bit capacity index).get point
      have high := (WordPort.bit_get capacity ports.target index _).symm.trans
        ((congrArg reading actual).trans
          ((state_high_read params within ports grouped.1.1.1.1 grouped.1.1.1.2 value
            grouped.2.1 grouped.2.2 ports.target index above).trans
            (congrArg reading rebuilt)))
      have retained := high.trans (WordPort.bit_get capacity ports.target index state)
      have beforeZero := Nat.testBit_eq_false_of_lt
        (targetBound.trans_le (Nat.pow_le_pow_right (by decide) above))
      have afterZero := Nat.testBit_eq_false_of_lt
        (value.isLt.trans_le (Nat.pow_le_pow_right (by decide) above))
      exact retained.trans (beforeZero.trans afterZero.symm)
  exact congrArg Fin.val same

/-- Active canonical operands give the exact full-capacity mathematical modular sum. -/
lemma ordinary_active_value (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (selected : let grouped := (Placement.layout within ports).grouping state
      (enable params within ports).get grouped.2 = true)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : (ports.target.value state).val < Arithmetic.Sparse.modulus params) :
    let grouped := (Placement.layout within ports).grouping state
    (ports.target.value (ordinaryStep params within ports state)).val =
      (Arithmetic.Sparse.ModularAddition.modularSumWord params
        grouped.1.1.1.1 grouped.1.1.1.2).val := by
  let grouped := (Placement.layout within ports).grouping state
  exact target_value_of_active_step params within ports state clean
    (ordinaryStep params within ports)
    ((enable params within ports).get grouped.2)
    selected sourceCanonical targetCanonical
    (ordinary_label params within ports grouped.1.1.1.1 grouped.1.1.1.2 grouped.2.1 grouped.2.2)

/-- The fourth query has the same full target law under its own negative-normal control. -/
lemma exceptional_active_value (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (selected : let grouped := (Placement.layout within ports).grouping state
      ((enable params within ports).get grouped.2 && !(normal params within ports).get grouped.2)
          = true)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : (ports.target.value state).val < Arithmetic.Sparse.modulus params) :
    let grouped := (Placement.layout within ports).grouping state
    (ports.target.value (exceptionalStep params within ports state)).val =
      (Arithmetic.Sparse.ModularAddition.modularSumWord params
        grouped.1.1.1.1 grouped.1.1.1.2).val := by
  let grouped := (Placement.layout within ports).grouping state
  exact target_value_of_active_step params within ports state clean
    (exceptionalStep params within ports)
    ((enable params within ports).get grouped.2 && !(normal params within ports).get grouped.2)
    selected sourceCanonical targetCanonical
    (exceptional_label params within ports grouped.1.1.1.1 grouped.1.1.1.2 grouped.2.1 grouped.2.2)

end
end Point.Window.Query.Sparse.Source.Word
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
