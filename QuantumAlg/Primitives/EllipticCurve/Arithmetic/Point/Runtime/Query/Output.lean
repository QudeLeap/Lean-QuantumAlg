/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Update
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Boundary
import all QuantumAlg.Components.Encoded.BitGates.Word.Product

/-!
# Complete output label after ordinary loading, addition and clearing

The actual query output changes only its full target word. The source field
is restored by the same result clearing that follows the native addition.
The entire workspace, other point fields, address and selector suffix remain
in the equality. The word setter describes this label; it is not an extra
executable operation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit EncodedBit.WindowLookup

private lemma clear_source_target_comm {fieldWidth capacity : Nat}
    (within : fieldWidth ≤ capacity) (port : WordPort) (different : .work1 ≠ port)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    resultSetConstant (Window.resultWord within .work1) 0
        (resultSetConstant (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
          value state.1, state.2) =
      (resultSetConstant (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
        value (resultSetConstant (Window.resultWord within .work1) 0 state).1,
          (resultSetConstant (Window.resultWord within .work1) 0 state).2) := by
  have separate (left : Fin fieldWidth) (right : Fin capacity) :
      ((Window.resultWord within .work1).bit left).wire ≠
        ((Window.resultWord (Nat.le_refl capacity) port).bit right).wire :=
    GateSpec.prodLeftWire_ne
      (BinaryLabelEncoding.prod Window.addressEncoding (Window.extraEncoding capacity))
      (WordPort.bit_ports_disjoint capacity .work1 port different
        (Frame.Field.index within left) right)
  have commute := resultSetConstant_comm_of_disjoint (Window.encoding_surjective capacity)
    (Window.resultWord within .work1) (Window.resultWord (Nat.le_refl capacity) port)
    (Window.resultWord_distinct within .work1)
    (Window.resultWord_distinct (Nat.le_refl capacity) port) separate 0 value state
  change resultSetConstant (Window.resultWord within .work1) 0
      (resultSetConstant
        (Word.onProductLeft
          (BinaryLabelEncoding.prod Window.addressEncoding (Window.extraEncoding capacity))
          (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity)) value state) =
    resultSetConstant
      (Word.onProductLeft
        (BinaryLabelEncoding.prod Window.addressEncoding (Window.extraEncoding capacity))
        (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity)) value
      (resultSetConstant (Window.resultWord within .work1) 0 state) at commute
  rw [Word.resultSetConstant_onProductLeft, Word.resultSetConstant_onProductLeft] at commute
  exact commute

private def replaceWord {w : Nat} (port : WordPort) (value : Fin (2 ^ (w + 1)))
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, (resultSetConstant
    (⟨port.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1)) value state.2.1,
      state.2.2))

private def clearSource {w : Nat} (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, resultSetConstant (Window.resultWord (Nat.le_succ w) .work1) 0 state.2)

private lemma clear_after_update {w : Nat} (port : WordPort) (different : .work1 ≠ port)
    (value : Fin (2 ^ (w + 1))) (initial loaded result : RuntimeBank.Prefix w)
    (write : result = replaceWord port value loaded) (clear : clearSource loaded = initial) :
    clearSource result = replaceWord port value initial := by
  rw [write, ← clear]
  exact congrArg (Prod.mk loaded.1)
    (clear_source_target_comm (Nat.le_succ w) port different value loaded.2)

/-- The actual ordinary query changes only the complete arithmetic target.
The original zero source field is restored, with every other coordinate retained. -/
lemma ordinaryOutput_update {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (initial : RuntimeBank.Prefix w)
    (zero : ∀ index, ((Window.resultWord (Nat.le_succ w) .work1).bit index).get
      initial.2 = false)
    (workspace : (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
      (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)).1 =
        RuntimeWorkspace.withModulus w spec.extendedWord)
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)).2.1 = true)
    (sourceBound : ((Window.QueryColumns.assignment occurrence).source.fieldValue w
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)).2.1).val <
          spec.modulus)
    (targetBound : ((Window.QueryColumns.assignment occurrence).target.fieldValue w
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)).2.1).val <
          spec.modulus) :
    let loaded := loadedState w stream .work1 highRemaining lowWidth bounded fits table initial
    let result := runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded
      occurrence loaded
    ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence table initial =
      (initial.1, (resultSetConstant
        (⟨(Window.QueryColumns.assignment occurrence).target.bit (w + 1)⟩ :
          Word (Frame.encoding (w + 1)) (w + 1))
        ((Window.QueryColumns.assignment occurrence).target.value result.2.1) initial.2.1,
          initial.2.2)) := by
  intro loaded result
  have body := ordinaryBodyStep_update positive stream (highRemaining + lowWidth) bounded
    occurrence ordinary spec loaded workspace selected sourceBound targetBound
  let value := (Window.QueryColumns.assignment occurrence).target.value result.2.1
  have cleared : clearSource loaded = initial := by
    have restored := loadedState_resultClear w stream .work1 highRemaining lowWidth bounded fits
      table initial zero
    rw [resultSetConstant_eq] at restored
    exact restored
  unfold ordinaryOutput
  rw [resultSetConstant_eq]
  exact clear_after_update (Window.QueryColumns.assignment occurrence).target
    (Window.QueryColumns.assignment_target_ne occurrence) value initial loaded result body cleared

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
