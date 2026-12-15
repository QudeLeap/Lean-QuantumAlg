/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Failure
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Floors

/-! # Geometric rejection from actual prefix support and conditional gain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private structure CheckedRoundFloors {model : ExecutionModel}
    {base live : RuntimeCtx model.kind} {R : Register}
    (initial : State base R (model.HiddenState × Unit))
    (first : Circuit model base live) (pending : Circuit model live live)
    (environment : model.Environment) (flag : CInputRef live .bit) (floor : ℝ)
    (invariant : PrefixInvariant (model := model) live R) : Prop where
  initialized : invariant (first.execute environment R initial)
  preserves : ∀ {J : Type} [Fintype J]
    (before : State live R (model.HiddenState × J)), invariant before →
      invariant ((Circuit.ifBit flag (.id live) pending).execute environment R before)
  opening : floor ≤ (first.execute environment R initial).effectWeight
    (fun entry => acceptedEffect (fun store => (store.read flag).toBool) true entry.1)
  gain : ∀ {J : Type} [Fintype J] (before : State live R (model.HiddenState × J)),
    invariant before →
    supportedGain environment (fun store => (store.read flag).toBool) pending floor before

private lemma checked_round_residual {model : ExecutionModel}
    {base live : RuntimeCtx model.kind} {R : Register}
    (initial : State base R (model.HiddenState × Unit))
    (first : Circuit model base live) (pending : Circuit model live live)
    (environment : model.Environment) (flag : CInputRef live .bit) (floor : ℝ)
    (invariant : PrefixInvariant (model := model) live R) (later : Nat)
    (normal : initial.mass = 1) (bounded : floor ≤ 1)
    (steps : CheckedRoundFloors initial first pending environment flag floor invariant) :
    supportedRejectedMass initial first (.ifBit flag (.id live) pending)
      environment (fun store => (store.read flag).toBool) later ≤ (1 - floor) ^ (later + 1) :=
  assemble_selected_round_floors initial first pending environment flag invariant later floor
    bounded normal steps.initialized steps.preserves steps.opening steps.gain

private lemma admitted_mass {base : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {R : Register} (input : OracleInput services base R) :
    (State.skip input.state).mass = 1 :=
  (State.skip_mass (ctx := base) (Reference := R) (H := services.HiddenState)
    input.state).trans input.normalized

private lemma promoted_residual {probability : ENNReal} {actual bound : ℝ}
    (selected : probability = ENNReal.ofReal actual) (below : actual ≤ bound) :
    probability ≤ ENNReal.ofReal bound :=
  le_trans selected.le (ENNReal.ofReal_le_ofReal below)

private lemma checked_retry_residual
    {base live : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {capacity scalarWidth count : Nat} {R : Register}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (ports : VerificationPorts live capacity scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (input : OracleInput services base R) (later : Nat) (floor : ℝ) (bounded : floor ≤ 1)
    (invariant : PrefixInvariant (model := StoredWordInput.model services) live R)
    (steps : CheckedRoundFloors (model := StoredWordInput.model services)
      (State.skip input.state) first pending environment
      (.storage ports.accepted.toCStorageRef) floor invariant) :
    let run := checkedPositive first pending physical same reset ports later
    noneProbability run environment input ≤ ENNReal.ofReal ((1 - floor) ^ (later + 1)) := by
  let flag := CInputRef.storage ports.accepted.toCStorageRef
  let normalized := @admitted_mass base services R input
  let none := @checked_retry_none_mass base live services capacity scalarWidth count R
    first pending physical same reset ports environment input later
  have failure := @checked_round_residual (StoredWordInput.model services) base live R
    (State.skip input.state) first pending environment flag floor invariant later normalized
    bounded steps
  exact promoted_residual none failure

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
