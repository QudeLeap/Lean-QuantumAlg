/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pair
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Program

/-! # One fixed native center gate at the original first active mask position -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskPivot

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {count : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (selector : EncodedBit encoding) (target : Fin count → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire)
  (flags : Fin count → CInputRef ctx .bit) (phase : Bool)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def gate (index : Fin count) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  let native := if phase then selector.controlledZ physical oracles (target index) (outside index)
    else (GateSpec.cnot selector (target index) (outside index)).program physical oracles
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires native

private abbrev selectedGate (index : Fin count) : Circuit
    (Model (oracles := oracles) (services := services)) ctx ctx false :=
  .unitary (gate physical sameWires selector target outside phase index)

/-- The stored center chooses the first active actual position, including the empty mask. -/
def code : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskSelection.code flags (selectedGate physical sameWires selector target outside phase)
    (MaskPair.skip (ctx := ctx)) (List.ofFn id)

/-- The path retains all earlier actual flag tests and the selected native child. -/
def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      physical sameWires selector target outside flags phase).Path :=
  MaskSelection.record flags (selectedGate physical sameWires selector target outside phase)
    (MaskPair.skip (ctx := ctx))
    (fun index entry =>
      (entry, MaskPair.unitPath (gate physical sameWires selector target outside phase index)))
    (fun entry => (entry, MaskPair.unitPath (UnitaryCircuit.identity _ _ _)))
    (List.ofFn id) store

/-- The actual control gate reads the original flags and acts on the original two qubits. -/
def operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  MaskSelection.operator flags (fun index _ =>
    (gate physical sameWires selector target outside phase index).matrix environment)
    (fun _ => MaskPair.identityOperator (ctx := ctx) oracles environment) store (List.ofFn id)

/-- The fixed center's complete records retain every arbitrary external Reference block. -/
lemma execute_record
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code physical sameWires selector target outside flags phase)
      (record physical sameWires selector target outside flags phase)
      (operator physical sameWires selector target outside flags phase environment.quantum)
      environment Reference state := by
  exact MaskSelection.execute_record flags
    (selectedGate physical sameWires selector target outside phase)
    (MaskPair.skip (ctx := ctx)) _ _ _ _ environment
    (fun index ref {_} _ previous => MaskPair.unitary_execute environment
      (gate physical sameWires selector target outside phase index) ref previous)
    (fun ref {_} _ previous => MaskPair.unitary_execute environment
      (UnitaryCircuit.identity _ _ _) ref previous)
    (List.ofFn id) Reference state

/-- The native center takes one step for CNOT and three for its controlled phase. -/
lemma quantumTime_le (path : (code (oracles := oracles) (services := services)
    physical sameWires selector target outside flags phase).Path) :
    (code physical sameWires selector target outside flags phase).quantumTime path ≤
      if phase then 3 else 1 := by
  have center (index : Fin count)
      (path : (selectedGate (oracles := oracles) (services := services)
        physical sameWires selector target outside phase index).Path) :
      (selectedGate physical sameWires selector target outside phase index).quantumTime path ≤
        if phase then 3 else 1 := by
    change DepthExpr.depthEval Resource.Event.quantumDuration
      ((gate physical sameWires selector target outside phase index).eventDepth
        BitWord.model services) ≤ _
    unfold gate
    rw [unitaryOfEqualWires_depth]
    cases phase <;> exact Nat.le_refl _
  exact MaskSelection.quantumTime_le flags _ _ (List.ofFn id) _ center
    (fun _ => Nat.zero_le _) path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskPivot
