/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Validity

/-!
# Actual original-input table records after offset sampling

The table interpreter consumes the original p,a,G,Q from the post-offset
Store. Its same record preserves every caller read, including the actual raw
offset cell, and proves the complete finite G and negative Q tables. The original prime
subgroup promise supplies both point orders; no new input certificate is used
by the runtime program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation

open Execution ClassicalAlgorithms.EllipticCurve
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma witness_target_order {width capacity : Nat}
    (witness : EllipticCurve.Input.Witness width capacity) :
    addOrderOf witness.instanceData.targetPoint.toMathlib =
      witness.instanceData.subgroupOrder := by
  rw [affinePoint_addOrderOf_eq_orderOf]
  have divides : orderOf witness.instanceData.targetPoint.toGroupPoint ∣
      witness.instanceData.subgroupOrder := by
    rw [witness.instanceData.subgroupOrder_eq_orderOf]
    obtain ⟨scalar, actual⟩ := witness.instanceData.target_mem_span
    rw [← actual]
    exact orderOf_pow_dvd _
  rcases (Nat.dvd_prime witness.instanceData.subgroupOrder_prime).mp divides with one | prime
  · have underlying := congrArg GroupPoint.toMathlib (orderOf_eq_one_iff.mp one)
    change witness.instanceData.targetPoint.toMathlib = 0 at underlying
    exact False.elim (WeierstrassCurve.Affine.Point.some_ne_zero
      witness.instanceData.targetPoint.nonsingular underlying)
  · exact prime

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- One actual table record preserves all post-offset reads and interprets the original G/Q. -/
lemma tables_actualRecord_frame (baseCount : Nat)
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (large : 3 < witness.instanceData.subgroupOrder) :
    ∃ step : Store (resultCtx ctx width) × model.HiddenState →
        (Store (post ctx width baseCount) × model.HiddenState) ×
          (tables (model := model) baseCount input).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State (resultCtx ctx width) Reference (model.HiddenState × History)),
        (tables (model := model) baseCount input).execute environment Reference state =
          Eq.mp
            (congrArg
              (fun register : Register =>
                ExecutionState
                  (Store (post ctx width baseCount) ×
                    (model.HiddenState ×
                      (History × (tables (model := model) baseCount input).Path)))
                  (Register.prod register Reference))
              (post_register ctx width baseCount).symm)
            (state.mapClassical (fun entry =>
              let result := step (entry.1, entry.2.1)
              (result.1.1, (result.1.2, (entry.2.2, result.2)))))) ∧
      ∀ before,
        (∀ {shape : CShape} (observed : CInputRef (resultCtx ctx width) shape),
          (step before).1.1.read ((RetainedCells.transport (resultCtx ctx width)
            (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))).liftInput observed) =
              before.1.read observed) ∧
        (EllipticCurve.Input.valid witness (before.1.read (afterOffset input)) →
          WindowTables.Outer.Preparation.Signed.Constants (tableFrame ctx width baseCount)
              witness.curve (step before).1.1 ∧
            WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
              (tableFrame ctx width baseCount) witness.instanceData.basePoint
              witness.instanceData.targetPoint (step before).1.1) := by
  obtain ⟨step, equation, correct⟩ :=
    WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom_actualRecord_frame
      (model := model) baseCount witness.curve
      (afterOffset (EllipticCurve.Input.modulusRef input))
      (afterOffset (EllipticCurve.Input.coefficientARef input))
      (afterOffset (EllipticCurve.Input.generatorRef input))
      (afterOffset (EllipticCurve.Input.targetRef input)) environment
      witness.instanceData.basePoint witness.instanceData.targetPoint
      witness.instanceData.subgroupOrder witness.instanceData.subgroupOrder_prime large
      (witness_base_order witness) (witness_target_order witness)
      (ClassicalAlgorithms.Modular.modulusSpec_width_pos witness.curve.field)
  refine ⟨step, equation, ?_⟩
  intro before
  refine ⟨(correct before).1, ?_⟩
  intro validInput
  have modulusValue : before.1.read (afterOffset (EllipticCurve.Input.modulusRef input)) =
      .unsignedWord witness.curve.field.extendedWord := by
    change EllipticCurve.Input.Value.modulus (before.1.read (afterOffset input)) = _
    rw [validInput]
    rfl
  have coefficientValue : ((before.1.read
      (afterOffset (EllipticCurve.Input.coefficientARef input))).toNat :
        ZMod witness.curve.field.modulus) = witness.curve.curve.a := by
    change ((EllipticCurve.Input.Value.coefficientA
      (before.1.read (afterOffset input))).toNat : ZMod witness.curve.field.modulus) = _
    rw [EllipticCurve.Input.valid_coefficientA witness validInput]
    exact ZMod.natCast_zmod_val _
  have actual := (correct before).2 modulusValue coefficientValue
    (EllipticCurve.Input.valid_generator witness validInput)
    (EllipticCurve.Input.valid_target witness validInput)
  exact ⟨actual.1, actual.2.1⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation
