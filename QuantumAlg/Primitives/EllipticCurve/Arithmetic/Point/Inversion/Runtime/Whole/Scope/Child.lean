/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Semantics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Matrix.Original
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Classical.CounterDispatch.Frame.Execution

/-!
# Original matrices at the actual framed Whole child

Each positive caller block carries the earlier true-preparation Store witness.
The existing forward or backward child applies the original full matrix and
returns its exact real record. Preparation is not repeated. The allocation flag
is compared only on Store projections; its true path stays in incoming History.

The caller-coordinate equality retains the complete frame Store, hidden state,
old History, child Path and arbitrary external Reference on every quantum label.
It requires no clean quantum pool, no product state and no normalized branch.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}
  (controlWidth : Nat) (role : FoldPlacement.Role) (modulus : Nat) (nontrivial : 1 < modulus)
  (within : modulus.size ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- The actual forward child retains its exact record and the complete caller coordinates. -/
lemma framed_forward_execute_original (separate : Constants.Separate refs)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Frame.context ctx controlWidth) Reference (services.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → ∃ before : Store ctx,
      ((Frame.placement ctx controlWidth).store entry.1).1 =
        (Constants.prepareStep (model := StoredBits.model services) refs before true).1 ∧
      (before.read refs.input).toNat = modulus) :
    let original := match role with
      | .normal => ControlledResidentNormal.program modulus nontrivial
      | .reuse => ControlledResidentReuse.forward modulus nontrivial
    let expected := (unitaryOfEqualWires
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires (bankCore within original)).matrix environment.quantum
    Frame.ExecutesUnitaryRecord controlWidth
      (Whole.forward (services := services) role within sameWires refs scratch)
      (Whole.forwardRecord (services := services) role within sameWires refs scratch)
      expected environment Reference state := by
  let original := match role with
    | .normal => ControlledResidentNormal.program modulus nontrivial
    | .reuse => ControlledResidentReuse.forward modulus nontrivial
  let expected : UnitaryOperator ctx.register := (unitaryOfEqualWires
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires (bankCore within original)).matrix environment.quantum
  exact Frame.body_execute_unitary_record (ctx := ctx) (services := services) controlWidth
    (Whole.forward (services := services) role within sameWires refs scratch)
    (Whole.forwardRecord (services := services) role within sameWires refs scratch)
    (fun store => Whole.forwardOperator (services := services)
      role within sameWires refs scratch store environment.quantum)
    expected environment
    (fun reference _ _ initial => Whole.whole_forward_execute (services := services)
      role within sameWires
      refs scratch environment reference initial) Reference state (fun entry positive => by
        obtain ⟨before, prepared, read⟩ := supported entry positive
        have allocation :
            (Constants.prepareStep (model := StoredBits.model services) refs before true).1 =
            (Constants.prepareStep (model := StoredBits.model services) refs before false).1 := rfl
        have originalMatrix := Whole.whole_prepared_forward_original_matrix (services := services)
          role modulus nontrivial within sameWires refs scratch separate before read
          scratchInput scratchPlus scratchHalf environment.quantum
        exact (congrArg (fun store => Whole.forwardOperator (services := services)
          role within sameWires refs scratch store environment.quantum)
          (prepared.trans allocation)).trans originalMatrix)


/-- The actual backward child retains its exact record and the complete caller coordinates. -/
lemma framed_backward_execute_original (separate : Constants.Separate refs)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Frame.context ctx controlWidth) Reference (services.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → ∃ before : Store ctx,
      ((Frame.placement ctx controlWidth).store entry.1).1 =
        (Constants.prepareStep (model := StoredBits.model services) refs before true).1 ∧
      (before.read refs.input).toNat = modulus) :
    let original := match role with
      | .normal => ControlledResidentNormal.program modulus nontrivial
      | .reuse => ControlledResidentReuse.forward modulus nontrivial
    let expected := star ((unitaryOfEqualWires
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires (bankCore within original)).matrix environment.quantum)
    Frame.ExecutesUnitaryRecord controlWidth
      (Whole.backward (services := services) role within sameWires refs scratch)
      (Whole.backwardRecord (services := services) role within sameWires refs scratch)
      expected environment Reference state := by
  let original := match role with
    | .normal => ControlledResidentNormal.program modulus nontrivial
    | .reuse => ControlledResidentReuse.forward modulus nontrivial
  let expected : UnitaryOperator ctx.register := star ((unitaryOfEqualWires
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires (bankCore within original)).matrix environment.quantum)
  exact Frame.body_execute_unitary_record (ctx := ctx) (services := services) controlWidth
    (Whole.backward (services := services) role within sameWires refs scratch)
    (Whole.backwardRecord (services := services) role within sameWires refs scratch)
    (fun store => Whole.backwardOperator (services := services)
      role within sameWires refs scratch store environment.quantum)
    expected environment
    (fun reference _ _ initial => Whole.whole_backward_execute (services := services)
      role within sameWires
      refs scratch environment reference initial) Reference state (fun entry positive => by
        obtain ⟨before, prepared, read⟩ := supported entry positive
        have allocation :
            (Constants.prepareStep (model := StoredBits.model services) refs before true).1 =
            (Constants.prepareStep (model := StoredBits.model services) refs before false).1 := rfl
        have originalMatrix := Whole.whole_prepared_backward_original_matrix (services := services)
          role modulus nontrivial within sameWires refs scratch separate before read
          scratchInput scratchPlus scratchHalf environment.quantum
        exact (congrArg (fun store => Whole.backwardOperator (services := services)
          role within sameWires refs scratch store environment.quantum)
          (prepared.trans allocation)).trans originalMatrix)


end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
