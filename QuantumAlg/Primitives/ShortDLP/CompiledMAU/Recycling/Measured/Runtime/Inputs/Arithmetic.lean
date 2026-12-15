/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.One.Arithmetic
import all QuantumAlg.Util.ZModUnits

/-! # Original raw coprimality determines the genuinely produced canonical inverse -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
noncomputable section
open Execution ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Multiplication.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq
variable {ctx : RuntimeCtx .quantum} {width : Nat}

lemma canonical_value (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (before : Store (Ctx ctx width) × Model.HiddenState)
    (positive : 0 < (before.1.read (input modulus)).toNat)
    (fitted : (before.1.read (input modulus)).toNat ≤ 2 ^ width) :
    ((record base modulus environment before).1.1.read (canonicalRead (ctx := ctx) (width :=
      width))).toNat =
      (before.1.read (input base)).toNat % (before.1.read (input modulus)).toNat := by
  have frame := Native.Shared.One.record_frame (model := Model) (ctx := Ctx ctx width) (width
    := width) (canonicalRead (ctx := ctx) (width := width))
    (input modulus) (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))
    environment ((reduced base modulus before.1).1, before.2) (canonicalRead (ctx := ctx)
      (width := width))
    (Prepared.status_fresh (Native.decisionRead (Row.weightCell ctx width)))
    (Prepared.inverse_fresh (Native.decisionRead (Row.weightCell ctx width)))
  exact (congrArg CShape.Value.toNat frame).trans
    (Reduce.Native.reduceWord_toNat (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus) (canonical (ctx :=
      ctx) (width := width)) before.1 positive fitted)
private lemma unit_named (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : Model.Environment) (before : Store ctx × Model.HiddenState) (N : Nat)
    (readN : (before.1.read modulus).toNat = N) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (coefficientValue : (before.1.read coefficient).toNat =
      (unit : ZMod N).val) :
    (Native.Shared.One.record (model := Model) coefficient modulus status inverse environment
      before).1.1.read (Native.decisionRead status) = .bit true ∧
    ((Native.Shared.One.record (model := Model) coefficient modulus status inverse environment
      before).1.1.read (Native.decisionRead inverse)).toNat = ((unit⁻¹ : (ZMod N)ˣ) : ZMod
        N).val := by
  subst N
  exact Native.Shared.One.record_unit coefficient modulus status inverse environment before
    positive fitted unit coefficientValue

lemma raw_coprime_actual (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (before : Store (Ctx ctx width) × Model.HiddenState)
    (positive : 0 < (before.1.read (input modulus)).toNat)
    (fitted : (before.1.read (input modulus)).toNat ≤ 2 ^ width)
    (coprime : Nat.Coprime (before.1.read (input base)).toNat
      (before.1.read (input modulus)).toNat) :
    (record base modulus environment before).1.1.read
      (Native.decisionRead (status (ctx := ctx) (width := width))) = .bit true ∧
    ((record base modulus environment before).1.1.read
      (Native.decisionRead (inverse (ctx := ctx) (width := width)))).toNat =
      (((ModularMultiplication.unitOfCoprime coprime)⁻¹ :
        (ZMod (before.1.read (input modulus)).toNat)ˣ) :
        ZMod (before.1.read (input modulus)).toNat).val := by
  let unit := ModularMultiplication.unitOfCoprime coprime
  have value : (unit : ZMod (before.1.read (input modulus)).toNat).val =
      (before.1.read (input base)).toNat % (before.1.read (input modulus)).toNat := by
    exact (congrArg ZMod.val (ModularMultiplication.unitOfCoprime_coe coprime)).trans
      (ZMod.val_natCast _ _)
  have reduction := Reduce.Native.reduceWord_toNat (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus)
    (canonical (ctx := ctx) (width := width)) before.1 positive fitted
  have coefficientValue : ((reduced base modulus before.1).1.read
      (canonicalRead (ctx := ctx) (width := width))).toNat =
      (unit : ZMod (before.1.read (input modulus)).toNat).val :=
    reduction.trans value.symm
  have modulusValue := congrArg CShape.Value.toNat (reduced_modulus base modulus before.1)
  exact unit_named (canonicalRead (ctx := ctx) (width := width)) (input modulus)
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))
    environment ((reduced base modulus before.1).1, before.2) _ modulusValue positive fitted
    unit coefficientValue

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
