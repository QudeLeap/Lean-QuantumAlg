/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget
public import QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# Independent native mask specification on the original owned bank

Logical positions are the existing target's injective bank positions. Each is
located in the full original context by its complete physical wire record.
Uniqueness of physical identities makes this location independent of the
existence witness. The matrix specification is a mathematical product of
native X/identity matrices, not an executable factory or a selected-tree alias.
-/

namespace QuantumAlg.Gate.ClassicalMask.OwnedTarget

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} (target : OwnedTarget ctx width)

private lemma contextPosition_exists (index : Fin width) :
    ∃ position : Fin ctx.systemCount,
      ctx.quantumLayout.wire position = target.layout.wire (target.position index) := by
  have bankPresent : RuntimeEntry.ownedLayout target.key target.layout ∈ ctx.entries := by
    rw [target.entries]
    exact List.mem_append_right _ List.mem_cons_self
  have wirePresent : target.layout.wire (target.position index) ∈ ctx.quantumWires := by
    apply List.mem_flatMap.mpr
    exact ⟨_, bankPresent, List.mem_ofFn.mpr ⟨target.position index, rfl⟩⟩
  rw [← RuntimeCtx.quantumLayout_wires, QuantumLayout.wires, List.mem_ofFn] at wirePresent
  exact wirePresent

/-- The original context's unique physical position for one original logical target. -/
public def contextPosition (index : Fin width) : Fin ctx.systemCount :=
  (contextPosition_exists target index).choose

/-- Position selection retains the complete original physical identity and dimension. -/
public lemma ownedTarget_contextPosition_wire (index : Fin width) :
    ctx.quantumLayout.wire (target.contextPosition index) =
      target.layout.wire (target.position index) :=
  (contextPosition_exists target index).choose_spec

/-- Any independently named position on that physical identity is the identical target position. -/
public lemma ownedTarget_contextPosition_unique (index : Fin width)
    (position : Fin ctx.systemCount)
    (same : (ctx.quantumLayout.wire position).identity =
      (target.layout.wire (target.position index)).identity) :
    target.contextPosition index = position :=
  ctx.quantumLayout.position_eq_of_identity_eq
    ((congrArg QuantumWire.identity
      (target.ownedTarget_contextPosition_wire index)).trans same.symm)

/-- The same physical target has the same finite basis value under either position witness. -/
public lemma ownedTarget_contextPosition_value (index : Fin width)
    (position : Fin ctx.systemCount)
    (same : (ctx.quantumLayout.wire position).identity =
      (target.layout.wire (target.position index)).identity)
    (basis : ctx.register.Index) :
    (basis (target.contextPosition index)).val = (basis position).val :=
  congrArg (fun actual : Fin ctx.systemCount => (basis actual).val)
    (target.ownedTarget_contextPosition_unique index position same)

/-- Distinct logical targets remain distinct physical systems in the full original bank. -/
public lemma ownedTarget_contextPosition_injective : Function.Injective target.contextPosition := by
  intro first second same
  apply target.position.injective
  apply target.layout.identityInjective
  exact congrArg QuantumWire.identity
    ((target.ownedTarget_contextPosition_wire first).symm.trans
      ((congrArg ctx.quantumLayout.wire same).trans
        (target.ownedTarget_contextPosition_wire second)))

/-- Every selected original position is a qubit; unselected systems keep their own dimensions. -/
public lemma ownedTarget_contextPosition_qubit (index : Fin width) :
    (ctx.quantumLayout.wire (target.contextPosition index)).dimension = 2 :=
  (congrArg QuantumWire.dimension (target.ownedTarget_contextPosition_wire index)).trans
    (target.qubit index)

/-- The independent full-bank native X mask, in the original logical order and exact phase. -/
public def nativeMaskOperator {oracles : OracleModel}
    (environment : oracles.Interpretation) (mask : Fin width → Bool) :
    UnitaryOperator ctx.register :=
  (List.ofFn fun index : Fin width =>
    if mask index then
      (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (target.contextPosition index)
        (target.ownedTarget_contextPosition_qubit index)).matrix environment
    else 1).foldr (fun operation accumulated => accumulated * operation) 1

/-- With no selected bits, the complete original bank and all spectators have identity action. -/
public lemma ownedTarget_nativeMaskOperator_zero (target : OwnedTarget ctx 0)
    {oracles : OracleModel} (environment : oracles.Interpretation) (mask : Fin 0 → Bool) :
    target.nativeMaskOperator environment mask = 1 := by
  simp [nativeMaskOperator]

end

end QuantumAlg.Gate.ClassicalMask.OwnedTarget
