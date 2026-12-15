/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Modulus
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Canonical
import all QuantumAlg.Components.Encoded.Circuit.Reference

/-!
# Numerical columns of the actual ordinary runtime query body

The true enable and stream placement select the native operands. Active
addition reads the separately loaded modulus and retains its complete physical
complement. Disabled arithmetic permits arbitrary payload and workspace values.
Both conclusions include the literal inverse enable and the original reference.
The statements concern the arithmetic body between lookup and unlookup.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit

/-- The original complete label after the actual whole-digit enable. -/
private def numericEnabled {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, Window.Enable.step (w + 1) stream width bounded state.2)

/-- Native input in the same stream coordinates used by the actual query circuit. -/
def ordinaryNumericInput {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (streamPlacement w stream).grouping (numericEnabled stream width bounded state)

/-- The exact modular sum reassembled with the original complete native complement. -/
def ordinaryNumericNativeResult {w : Nat} (ports : PortAssignment)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (point : Frame.Raw (w + 1)) :
    RuntimeWorkspace.Data w × Frame.Raw (w + 1) :=
  let p := spec.extendedWord
  let a := MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.source.fieldValue w point)
  let b := MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.target.fieldValue w point)
  (RuntimeAddition.placement w ports).grouping.symm
    ((((p, ((a, MAU.ModularAddition.RuntimeModulus.sumWord p a b
      (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos spec)), false)), false),
        (true, (Frame.workBit (w + 1)).get point)),
      ((RuntimeAddition.placement w ports).grouping
        (RuntimeWorkspace.withModulus w p, point)).2)

private lemma native_step_numeric {w : Nat} (ports : PortAssignment)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    RuntimeAddition.step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point) =
      ordinaryNumericNativeResult ports spec point := by
  apply (RuntimeAddition.placement w ports).grouping.injective
  rw [RuntimeAddition.canonical_loaded w ports spec point selected sourceBound targetBound]
  exact ((RuntimeAddition.placement w ports).grouping.apply_symm_apply _).symm

/-- The complete numerical output includes the original stream and inverse-enable placements. -/
def ordinaryNumericResult {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  let input := ordinaryNumericInput stream width bounded state
  let next := ordinaryNumericNativeResult (Window.QueryColumns.assignment occurrence) spec input.2.1
  let returned := (streamPlacement w stream).grouping.symm (next.1, (next.2, input.2.2))
  (returned.1, Window.Enable.step (w + 1) stream width bounded returned.2)

private lemma placedPointStep_ordinary (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) (state : RuntimeBank.Prefix w) :
    placedPointStep w positive stream occurrence state =
      ordinaryStep w stream occurrence state := by
  unfold placedPointStep pointStep
  rw [ite_eq_right ordinary]
  rfl

/-- Active numerical data determine the actual complete body output without a separate operator
or grouping assumption; the workspace condition is imposed on the real selected input. -/
lemma ordinaryBodyStep_numeric {w : Nat} (positive : 0 < w) (stream : Fin 2)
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
      ordinaryNumericResult stream width bounded occurrence spec state := by
  let input := ordinaryNumericInput stream width bounded state
  let next := ordinaryNumericNativeResult (Window.QueryColumns.assignment occurrence) spec input.2.1
  have native : RuntimeAddition.step w (Window.QueryColumns.assignment occurrence)
      (input.1, input.2.1) = next := by
    rw [show input.1 = RuntimeWorkspace.withModulus w spec.extendedWord from loaded]
    exact native_step_numeric (Window.QueryColumns.assignment occurrence) spec input.2.1
      selected sourceBound targetBound
  have middle : ordinaryStep w stream occurrence (numericEnabled stream width bounded state) =
      (streamPlacement w stream).grouping.symm (next.1, (next.2, input.2.2)) := by
    change (streamPlacement w stream).grouping.symm
      (let output := RuntimeAddition.step w (Window.QueryColumns.assignment occurrence)
        (input.1, input.2.1)
       (output.1, (output.2, input.2.2))) = _
    rw [native]
  change numericEnabled stream width bounded
    (placedPointStep w positive stream occurrence (numericEnabled stream width bounded state)) = _
  rw [placedPointStep_ordinary w positive stream occurrence ordinary, middle]
  rfl

/-- A false actual arithmetic control makes the entire ordinary body identity, with no payload,
canonical-residue, workspace-initialization, or normal-selector condition. -/
lemma ordinaryBodyStep_disabled {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w)
    (disabled : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 = false) :
    runtimeQueryBodyStep w positive stream width bounded occurrence state = state := by
  have middle : ordinaryStep w stream occurrence (numericEnabled stream width bounded state) =
      numericEnabled stream width bounded state := by
    change (streamPlacement w stream).grouping.symm
      (RuntimeAddition.windowStep w (Window.QueryColumns.assignment occurrence)
        (ordinaryNumericInput stream width bounded state)) = _
    rw [RuntimeAddition.windowStep_inactive w (Window.QueryColumns.assignment occurrence)
      (ordinaryNumericInput stream width bounded state) disabled]
    exact (streamPlacement w stream).grouping.symm_apply_apply _
  change numericEnabled stream width bounded
    (placedPointStep w positive stream occurrence (numericEnabled stream width bounded state)) = _
  rw [placedPointStep_ordinary w positive stream occurrence ordinary, middle]
  unfold numericEnabled
  rw [Window.Enable.step_step]

/-- A complete physical label beside its unchanged original reference coordinate. -/
private def numericReferenceKet {ctx : RuntimeCtx .quantum} {w : Nat}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (state : RuntimeBank.Prefix w) {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  (NormalizedVector.ket (R := ctx.register.prod Reference)
    (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
      ((QubitLayout.canonical _).basisEquiv.symm ((RuntimeBank.prefixEncoding w).encode state)),
      reference)).vec

private lemma body_reference_ket {ctx : RuntimeCtx .quantum} {w : Nat}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (positive : 0 < w) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) (environment : OracleModel.empty.Interpretation)
    (initial final : RuntimeBank.Prefix w)
    (actual : runtimeQueryBodyStep w positive stream width bounded occurrence initial = final)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          (body w positive stream width bounded occurrence)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (numericReferenceKet sameWires initial reference) =
      numericReferenceKet sameWires final reference := by
  apply UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout sameWires
    (body w positive stream width bounded occurrence) environment initial final _ reference
  simpa only [actual] using
    (runtimeQueryBody_realizes w positive stream width bounded occurrence
      environment).apply_encoded_ket
      initial

/-- Every active basis column of the actual ordinary body has the exact numerical output and
phase on the full runtime bank tensored with an arbitrary original reference. -/
lemma ordinaryBody_numeric_ket {ctx : RuntimeCtx .quantum} {w : Nat}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (positive : 0 < w) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (environment : OracleModel.empty.Interpretation)
    (state : RuntimeBank.Prefix w)
    (loaded : (ordinaryNumericInput stream width bounded state).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord)
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 = true)
    (sourceBound : ((Window.QueryColumns.assignment occurrence).source.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus)
    (targetBound : ((Window.QueryColumns.assignment occurrence).target.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          (body w positive stream width bounded occurrence)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (numericReferenceKet sameWires state reference) =
      numericReferenceKet sameWires
        (ordinaryNumericResult stream width bounded occurrence spec state) reference := by
  exact body_reference_ket sameWires positive stream width bounded occurrence environment state _
    (ordinaryBodyStep_numeric positive stream width bounded occurrence ordinary spec state loaded
      selected sourceBound targetBound) reference

/-- Every disabled basis column retains all original payload, workspace, suffix and reference
values through the actual enable, ordinary arithmetic and inverse-enable body. -/
lemma ordinaryBody_disabled_ket {ctx : RuntimeCtx .quantum} {w : Nat}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (positive : 0 < w) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (environment : OracleModel.empty.Interpretation) (state : RuntimeBank.Prefix w)
    (disabled : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 = false)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          (body w positive stream width bounded occurrence)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (numericReferenceKet sameWires state reference) =
      numericReferenceKet sameWires state reference := by
  exact body_reference_ket sameWires positive stream width bounded occurrence environment
    state state
    (ordinaryBodyStep_disabled positive stream width bounded occurrence ordinary state disabled)
    reference

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
