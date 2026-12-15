/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.One.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Uniqueness

/-!
# Canonical inverse writes of one fixed actual stored-modulus producer

Uniqueness of complete actual execution records transfers the existing
nondegenerate inverse postcondition to the same record used at modulus one.
The caller supplies only the interpretation of its original coefficient read;
the inverse read is a consequence of the paid producer's returned Store.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared.One

open Execution ClassicalAlgorithms.Modular

noncomputable section

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The original unit postcondition belongs to this same fixed complete actual record. -/
lemma record_original_unit (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : model.Environment) (before : Store ctx × model.HiddenState)
    (spec : ModulusSpec width) (semantic : Residue spec)
    (modulusValue : (before.1.read modulus).toNat = spec.modulus)
    (coefficientValue : (before.1.read coefficient).toNat = semantic.val)
    (coprime : Nat.Coprime semantic.val spec.modulus) :
    (record coefficient modulus status inverse environment before).1.1.read
      (decisionRead status) = .bit true ∧
    ((record coefficient modulus status inverse environment before).1.1.read
      (decisionRead inverse)).toNat = (Engine.inverseCoefficient spec semantic).val := by
  obtain ⟨old, equation, correct⟩ := withCheckedInverse_actualRecord
    (model := model) (environment := environment) spec coefficient modulus status inverse
  have same := Circuit.executionRecord_unique
    (withCheckedInverse (model := model) coefficient modulus status inverse) environment
    (record coefficient modulus status inverse environment) old
    (record_execute coefficient modulus status inverse environment) equation
  have actual := (correct before).2 semantic modulusValue coefficientValue
  have enabled : Engine.unitDecision spec semantic = true :=
    (Engine.checkedEngine_unitDecision_true_iff spec semantic).mpr coprime
  rw [same]
  exact ⟨actual.1.trans (congrArg CShape.Value.bit enabled), actual.2.1 enabled⟩

/-- Every positive fitted modulus, including one, produces the canonical inverse-unit read. -/
lemma record_unit (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : model.Environment) (before : Store ctx × model.HiddenState)
    (positive : 0 < (before.1.read modulus).toNat)
    (fitted : (before.1.read modulus).toNat ≤ 2 ^ width)
    (unit : (ZMod (before.1.read modulus).toNat)ˣ)
    (coefficientValue : (before.1.read coefficient).toNat =
      (unit : ZMod (before.1.read modulus).toNat).val) :
    (record coefficient modulus status inverse environment before).1.1.read
      (decisionRead status) = .bit true ∧
    ((record coefficient modulus status inverse environment before).1.1.read
      (decisionRead inverse)).toNat =
      ((unit⁻¹ : (ZMod (before.1.read modulus).toNat)ˣ) :
        ZMod (before.1.read modulus).toNat).val := by
  let : NeZero (before.1.read modulus).toNat := ⟨by omega⟩
  by_cases one : (before.1.read modulus).toNat = 1
  · have actual := record_one coefficient modulus status inverse environment before one
    have bound := ZMod.val_lt
      ((unit⁻¹ : (ZMod (before.1.read modulus).toNat)ˣ) :
        ZMod (before.1.read modulus).toNat)
    exact ⟨actual.1, actual.2.trans (by omega)⟩
  · let spec : ModulusSpec width := ⟨(before.1.read modulus).toNat, by omega, fitted⟩
    let semantic : Residue spec := ⟨(before.1.read coefficient).toNat, by
      rw [coefficientValue]
      exact ZMod.val_lt _⟩
    have coprime : Nat.Coprime semantic.val spec.modulus := by
      change Nat.Coprime (before.1.read coefficient).toNat (before.1.read modulus).toNat
      rw [coefficientValue]
      exact ZMod.val_coe_unit_coprime unit
    have actual := record_original_unit coefficient modulus status inverse environment
      before spec semantic rfl rfl coprime
    refine ⟨actual.1, actual.2.trans ?_⟩
    rw [Engine.inverseCoefficient_eq_candidate spec semantic coprime]
    change ((semantic.val : ZMod spec.modulus)⁻¹).val = _
    change (((before.1.read coefficient).toNat : ZMod (before.1.read modulus).toNat)⁻¹).val = _
    rw [coefficientValue, ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared.One
