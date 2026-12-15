/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Projected
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Storage

/-! # Static width specialization of one physical sparse query -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx width lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

/-- This choice is made at construction time, before a Store or a path is available. -/
def selected : Circuit (Model (services := services)) ctx ctx :=
  match width with
  | 0 | 1 | 2 => scopedCircuit p bank wires roles different results separate body
  | extra + 3 =>
    if WordPhase.affordable extra lowWidth highRemaining then
      query p bank wires roles different results separate body
    else scopedCircuit p bank wires roles different results separate body

/-- One reduction rule shared by the all-path proofs for both implementations. -/
lemma selected_branch {extra : Nat}
    (point : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
    (whole : point.physical.toQuantum.wires = bank.layout.wires)
    (work : ∀ i, (point.parity i).role = .workspace)
    (unique : Function.Injective (fun i => (point.parity i).key))
    (outputs : Function.Injective (fun i => (point.output i).key))
    (outside : ∀ i, (point.output i).key ≠ point.mask.key) :
    selected (services := services) point bank whole work unique outputs outside body =
      if WordPhase.affordable extra lowWidth highRemaining then
        query point bank whole work unique outputs outside body
      else scopedCircuit point bank whole work unique outputs outside body := rfl

attribute [local irreducible] Circuit.execute Circuit.pathFintype Circuit.executeForgettingPath

/-- Replacing the paid implementation retains the original carrier, state and history. -/
lemma selected_projected
    (environment : (Model (services := services)).Environment) (reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx reference (services.HiddenState × History))
    (onto : Function.Surjective encoding.encode) :
    Circuit.executeForgettingPath environment reference
      (selected p bank wires roles different results separate body) state =
    Circuit.executeForgettingPath environment reference
      (scopedCircuit p bank wires roles different results separate body) state := by
  match width with
  | 0 | 1 | 2 => rfl
  | extra + 3 =>
    rw [selected_branch]
    split
    · exact projected _ _ _ _ _ _ _ body environment reference state onto
    · rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
