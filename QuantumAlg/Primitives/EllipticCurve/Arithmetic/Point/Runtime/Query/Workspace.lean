/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Numeric
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Workspace

/-!
# Complete workspace through the ordinary runtime query body

The actual enable, stream-placed addition and inverse enable restore the entire
loaded workspace. The arithmetic operand bounds apply only when the actual
coherent control selects addition; the disabled branch accepts arbitrary data.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit

private lemma streamPlacement_symm_workspace (w : Nat) (stream : Fin 2)
    (state : RuntimeBank.Prefix w) :
    ((streamPlacement w stream).grouping.symm state).1 = state.1 := by
  have actual := congrArg (fun label : RuntimeBank.Prefix w => label.1)
    ((streamPlacement w stream).grouping.apply_symm_apply state)
  rw [streamPlacement_grouping] at actual
  exact actual

/-- A canonical loaded workspace is restored by the actual complete ordinary query body.
The operand bounds are required only when its actual coherent arithmetic control is true. -/
lemma ordinaryBodyStep_workspace {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (state : RuntimeBank.Prefix w)
    (loaded : (ordinaryNumericInput stream width bounded state).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord)
    (admitted : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
        (ordinaryNumericInput stream width bounded state).2.1 = true →
      ((Window.QueryColumns.assignment occurrence).source.fieldValue w
        (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus ∧
      ((Window.QueryColumns.assignment occurrence).target.fieldValue w
        (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus) :
    (runtimeQueryBodyStep w positive stream width bounded occurrence state).1 = state.1 := by
  let input := ordinaryNumericInput stream width bounded state
  have native :
      (RuntimeAddition.windowStep w (Window.QueryColumns.assignment occurrence) input).1 =
        input.1 := by
    change (RuntimeAddition.step w (Window.QueryColumns.assignment occurrence)
      (input.1, input.2.1)).1 = input.1
    by_cases selected :
        (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get input.2.1 = true
    · rw [show input.1 = RuntimeWorkspace.withModulus w spec.extendedWord from loaded]
      exact RuntimeAddition.canonical_loaded_workspace w
        (Window.QueryColumns.assignment occurrence) spec input.2.1 selected
        (admitted selected).1 (admitted selected).2
    · have disabled :
          (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get input.2.1 = false :=
        Bool.eq_false_iff.mpr selected
      rw [RuntimeAddition.inactive_of_original w (Window.QueryColumns.assignment occurrence)
        (input.1, input.2.1) disabled]
  change (placedPointStep w positive stream occurrence
    (numericEnabled stream width bounded state)).1 = state.1
  rw [placedPointStep_ordinary w positive stream occurrence ordinary]
  change ((streamPlacement w stream).grouping.symm
    (RuntimeAddition.windowStep w (Window.QueryColumns.assignment occurrence) input)).1 = state.1
  rw [streamPlacement_symm_workspace, native]
  rw [show input = (streamPlacement w stream).grouping
    (numericEnabled stream width bounded state) from rfl, streamPlacement_grouping]
  rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
