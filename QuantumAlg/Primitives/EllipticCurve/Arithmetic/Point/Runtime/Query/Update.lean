/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Update
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor.Action

/-!
# Complete target replacement through the actual ordinary query body

The original enable, stream placement, modular sum, inverse stream placement
and inverse enable change only the complete target word on canonical active
inputs. The complete workspace, other words, point metadata, address and extra
selector positions retain their original values. Word replacement describes
the real resulting label and supplies no executable overwrite operation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit EncodedBit.WindowLookup

private def fullPointWord (w : Nat) (port : WordPort) :
    Word (RuntimeBank.prefixEncoding w) (w + 1) :=
  ⟨fun index => BinaryLabelEncoding.prodRightBit
    (RuntimeWorkspace.encoding w) (Window.encoding (w + 1))
    (Window.pointBit (w + 1) (port.bit (w + 1) index))⟩

private lemma fullPointWord_set (w : Nat) (port : WordPort) (value : Fin (2 ^ (w + 1)))
    (state : RuntimeBank.Prefix w) :
    resultSetConstant (fullPointWord w port) value state =
      (state.1, (resultSetConstant
        (⟨port.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1)) value state.2.1,
          state.2.2)) := by
  unfold resultSetConstant
  rw [Word.xorConstantStep_eq_indicesStep, Word.xorConstantStep_eq_indicesStep]
  have lifted (indices : List (Fin (w + 1))) (state : RuntimeBank.Prefix w) :
      Word.xorConstantIndicesStep (fullPointWord w port) indices state =
        (state.1, (Word.xorConstantIndicesStep
          (⟨port.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1)) indices state.2.1,
            state.2.2)) := by
    induction indices generalizing state with
    | nil => rfl
    | cons index rest ih => exact ih (((fullPointWord w port).bit index).flip state)
  exact lifted _ state

private lemma action_set_comm {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} (action : Data → Data) (word : Word encoding width)
    (reads : ∀ index state, (word.bit index).get (action state) = (word.bit index).get state)
    (flips : ∀ index state, action ((word.bit index).flip state) =
      (word.bit index).flip (action state))
    (value : Fin (2 ^ width)) (state : Data) :
    action (resultSetConstant word value state) = resultSetConstant word value (action state) := by
  unfold resultSetConstant
  rw [Word.action_xorConstantStep_comm action word _ flips state]
  simp_rw [reads]

private lemma toggle_commutes {Data : Type} {encoding : BinaryLabelEncoding Data}
    {count : Nat} (ports : Word.OneDirtyLayout (encoding := encoding) count)
    (bit : EncodedBit encoding) (state : Data)
    (same : ∀ i, (ports.source.bit i).get (bit.flip state) = (ports.source.bit i).get state) :
    Window.Enable.toggleStep ports (bit.flip state) =
      bit.flip (Window.Enable.toggleStep ports state) := by
  unfold Window.Enable.toggleStep
  simp_rw [same]
  split_ifs
  · rfl
  · exact EncodedBit.flip_comm ports.output bit state

private lemma enabled_point_flip {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (port : WordPort) (index : Fin (w + 1)) (state : RuntimeBank.Prefix w) :
    numericEnabled stream width bounded (((fullPointWord w port).bit index).flip state) =
      ((fullPointWord w port).bit index).flip (numericEnabled stream width bounded state) := by
  have readings (digit : Fin (width + 1)) :
      (Window.digitBit (w + 1) stream width bounded digit).get
          ((Window.pointBit (w + 1) (port.bit (w + 1) index)).flip state.2) =
        (Window.digitBit (w + 1) stream width bounded digit).get state.2 := by
    refine Fin.cases ?_ (fun address => ?_) digit
    · change (Window.streamBit (w + 1) stream).get _ =
        (Window.streamBit (w + 1) stream).get _
      unfold Window.streamBit
      split_ifs <;> cases port <;> rfl
    · rfl
  change (state.1, Window.Enable.step (w + 1) stream width bounded
      ((Window.pointBit (w + 1) (port.bit (w + 1) index)).flip state.2)) =
    (state.1, (Window.pointBit (w + 1) (port.bit (w + 1) index)).flip
      (Window.Enable.step (w + 1) stream width bounded state.2))
  apply congrArg (fun label : Window.Raw (w + 1) => (state.1, label))
  exact toggle_commutes (Window.Enable.layout (w + 1) stream width bounded)
    (Window.pointBit (w + 1) (port.bit (w + 1) index)) state.2 readings

private lemma enabled_point_set {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (port : WordPort) (value : Fin (2 ^ (w + 1))) (state : RuntimeBank.Prefix w) :
    numericEnabled stream width bounded (resultSetConstant (fullPointWord w port) value state) =
      resultSetConstant (fullPointWord w port) value
        (numericEnabled stream width bounded state) := by
  apply action_set_comm _ (fullPointWord w port)
  · intro index label
    change (port.bit (w + 1) index).get (numericEnabled stream width bounded label).2.1 =
      (port.bit (w + 1) index).get label.2.1
    simp only [WordPort.bit_get]
    exact congrArg (fun word : Fin (2 ^ (w + 1)) => word.val.testBit index.val)
      (enabled_word stream width bounded port label)
  · exact enabled_point_flip stream width bounded port

private lemma stream_point_set (w : Nat) (stream : Fin 2) (port : WordPort)
    (value : Fin (2 ^ (w + 1))) (state : RuntimeBank.Prefix w) :
    (streamPlacement w stream).grouping (resultSetConstant (fullPointWord w port) value state) =
      resultSetConstant (fullPointWord w port) value
        ((streamPlacement w stream).grouping state) := by
  apply action_set_comm _ (fullPointWord w port)
  · intro index label
    change (port.bit (w + 1) index).get ((streamPlacement w stream).grouping label).2.1 =
      (port.bit (w + 1) index).get label.2.1
    simp only [WordPort.bit_get]
    exact congrArg (fun word : Fin (2 ^ (w + 1)) => word.val.testBit index.val)
      (stream_word w stream port label)
  · intro index label
    simp only [streamPlacement_grouping, Window.streamPlacement_grouping]
    split_ifs <;> cases port <;> rfl

private lemma stream_symm_point_set (w : Nat) (stream : Fin 2) (port : WordPort)
    (value : Fin (2 ^ (w + 1))) (state : RuntimeBank.Prefix w) :
    (streamPlacement w stream).grouping.symm
        (resultSetConstant (fullPointWord w port) value state) =
      resultSetConstant (fullPointWord w port) value
        ((streamPlacement w stream).grouping.symm state) := by
  apply (streamPlacement w stream).grouping.injective
  rw [Equiv.apply_symm_apply, stream_point_set, Equiv.apply_symm_apply]

private lemma placed_word_update {w : Nat} (positive : Nat.lt 0 w) (stream : Fin 2)
    (width : Nat) (bounded : Nat.le width 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w) (value : Fin (2 ^ (w + 1)))
    (middle : let input := ordinaryNumericInput stream width bounded state
              let ports := Window.QueryColumns.assignment occurrence
              RuntimeAddition.windowStep w ports input =
                resultSetConstant (fullPointWord w ports.target) value input) :
    runtimeQueryBodyStep w positive stream width bounded occurrence state =
      resultSetConstant (fullPointWord w (Window.QueryColumns.assignment occurrence).target)
        value state := by
  let input := ordinaryNumericInput stream width bounded state
  let ports := Window.QueryColumns.assignment occurrence
  dsimp only at middle
  change numericEnabled stream width bounded
    (placedPointStep w positive stream occurrence (numericEnabled stream width bounded state)) = _
  rw [placedPointStep_ordinary w positive stream occurrence ordinary]
  change numericEnabled stream width bounded
    ((streamPlacement w stream).grouping.symm (RuntimeAddition.windowStep w ports input)) = _
  rw [middle, stream_symm_point_set]
  change numericEnabled stream width bounded
    (resultSetConstant (fullPointWord w ports.target) value
      ((streamPlacement w stream).grouping.symm
        ((streamPlacement w stream).grouping (numericEnabled stream width bounded state)))) = _
  rw [Equiv.symm_apply_apply, enabled_point_set]
  have twice : numericEnabled stream width bounded
      (numericEnabled stream width bounded state) = state := by
    unfold numericEnabled
    rw [Window.Enable.step_step]
  rw [twice]

/-- The real complete ordinary body changes only its full target word under its active bounds. -/
lemma ordinaryBodyStep_update {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (state : RuntimeBank.Prefix w)
    (loaded : (ordinaryNumericInput stream width bounded state).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord)
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 = true)
    (sourceBound : ((Window.QueryColumns.assignment occurrence).source.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus)
    (targetBound : ((Window.QueryColumns.assignment occurrence).target.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus) :
    runtimeQueryBodyStep w positive stream width bounded occurrence state =
      (state.1, (resultSetConstant
        (⟨(Window.QueryColumns.assignment occurrence).target.bit (w + 1)⟩ :
          Word (Frame.encoding (w + 1)) (w + 1))
        ((Window.QueryColumns.assignment occurrence).target.value
          (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1) state.2.1,
            state.2.2)) := by
  let input := ordinaryNumericInput stream width bounded state
  let ports := Window.QueryColumns.assignment occurrence
  let next := RuntimeAddition.step w ports (input.1, input.2.1)
  have native : RuntimeAddition.step w ports (input.1, input.2.1) =
      (input.1, resultSetConstant
        (⟨ports.target.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
        (ports.target.value next.2) input.2.1) := by
    dsimp only [next]
    rw [show input.1 = RuntimeWorkspace.withModulus w spec.extendedWord from loaded]
    exact RuntimeAddition.canonical_loaded_update w ports spec input.2.1
      selected sourceBound targetBound
  have middle : RuntimeAddition.windowStep w ports input =
      resultSetConstant (fullPointWord w ports.target) (ports.target.value next.2) input := by
    rw [fullPointWord_set]
    exact congrArg (fun pair : RuntimeWorkspace.Data w × Frame.Raw (w + 1) =>
      (pair.1, (pair.2, input.2.2))) native
  have actual := placed_word_update positive stream width bounded occurrence ordinary
    state (ports.target.value next.2) middle
  have output := ordinaryBodyStep_word_value positive stream width bounded occurrence ordinary
    ports.target state
  rw [show ports.target.value next.2 = ports.target.value
      (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1 from output.symm,
    fullPointWord_set] at actual
  exact actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
