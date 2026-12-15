/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # Positive Store-read support follows the actual finite records through workspace scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset

noncomputable section

private lemma map_read_support {outer inner : RuntimeCtx .quantum}
    {R : Register} {H J : Type}
    [Fintype H] [Fintype J] {decision : DecidableEq (Store inner × J)}
    {shape : CShape} (read : CInputRef outer shape) (after : CInputRef inner shape)
    (valid : shape.Value → Prop) (state : State outer R H)
    (update : Store outer × H → Store inner × J)
    (output : State inner R J)
    (matrix : ∀ result, (output.block result).mass =
      ((@ExecutionState.mapClassical _ _ _ _ (outer.register.prod R)
        decision state update).block result).mass)
    (preserves : ∀ origin, (update origin).1.read after = origin.1.read read)
    (support : ReadSupport state read valid) : ReadSupport output after valid := by
  intro result positive
  rw [matrix result] at positive
  obtain ⟨origin, mapped, openMass⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state update result).mp positive
  exact (congrArg valid
    ((congrArg (fun entry => entry.1.read after) mapped).symm.trans
      (preserves origin))).mpr (support origin openMass)

private lemma mapHistory_read_support {ctx : RuntimeCtx .quantum} {R : Register}
    {H J : Type} [Fintype H] [Fintype J] {shape : CShape}
    (state : State ctx R H) (map : H → J) (read : CInputRef ctx shape)
    (valid : shape.Value → Prop) (support : ReadSupport state read valid) :
    ReadSupport (State.mapHistory state map) read valid :=
  map_read_support read read valid state (fun entry => (entry.1, map entry.2))
    _ (fun _ => rfl) (fun _ => rfl) support

private lemma applyUnitary_read_support {ctx : RuntimeCtx .quantum} {R : Register}
    {H : Type} [Fintype H] {shape : CShape} (state : State ctx R H)
    (operator : Store ctx × H → UnitaryOperator (ctx.register.prod R))
    (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (support : ReadSupport state read valid) :
    ReadSupport (state.applyUnitary operator) read valid := by
  intro returned positive
  rw [ExecutionState.applyUnitary_block_mass] at positive
  exact support returned positive

private lemma pushWorkspace_read_support {ctx : RuntimeCtx .quantum} {R : Register}
    {H : Type} [Fintype H] (key : StorageKey) (cell : CShape) (fresh : key ∉ ctx.keys)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (state : State ctx R H) (support : ReadSupport state read valid) :
    ReadSupport (state.pushWorkspace key cell fresh) (read.underWorkspace key cell fresh)
      valid :=
  map_read_support read _ valid state
    (fun entry => (entry.1.pushWorkspace key cell fresh, entry.2)) _
    (fun result => congrArg (fun output => (output.block result).mass)
      (State.state_pushWorkspace_as_mapClassical key cell fresh R state))
    (fun entry => Store.read_pushWorkspace_underWorkspace entry.1 key cell fresh read) support

private lemma popWorkspace_read_support {ctx : RuntimeCtx .quantum} {R : Register}
    {H : Type} [Fintype H] (key : StorageKey) (cell : CShape) (fresh : key ∉ ctx.keys)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (state : State (ctx.addWorkspace key cell fresh) R H)
    (support : ReadSupport state (read.underWorkspace key cell fresh) valid) :
    ReadSupport (State.popWorkspace key cell fresh state) read valid :=
  map_read_support _ read valid state
    (fun entry => (Store.popWorkspace key cell fresh entry.1, entry.2)) _
    (fun result => congrArg (fun output => (output.block result).mass)
      (State.state_popWorkspace_as_mapClassical key cell fresh R state))
    (fun entry => Store.read_popWorkspace_underWorkspace key cell fresh entry.1 read) support

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
