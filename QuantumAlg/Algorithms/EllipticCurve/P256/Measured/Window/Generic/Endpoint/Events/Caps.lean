/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Inventory
import all QuantumAlg.Core.Base.Accounting.ResourcePool.Caps

/-! # Exact quantum limits and all-path native charge -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open EncodedBit PrimeFieldShortWeierstrass
open Arithmetic.P256.Point.Window.Sampling
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open Arithmetic.Point.Window.Query.Sparse.Source.WindowProgramData
open Arithmetic.Point.Window.Sampling.Recovery
open ResourcePool (filter_literalScale)

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Circuit.resourcePool

private def literalQuantumAllowance : ResourcePool ClosedModel :=
  ResourcePool.singleton (model := ClosedModel) (.measurement (2 : ℕ+)) 215432 +
    (ResourcePool.singleton (model := ClosedModel) (.preparation (2 : ℕ+)) 854 +
      (ResourcePool.singleton (model := ClosedModel) (.gate .singleQubit) 25700867624 +
        (ResourcePool.singleton (model := ClosedModel) (.gate .cnot) 81134896044 +
          ResourcePool.singleton (model := ClosedModel) (.gate .toffoli) 99272733288)))

/-- Fixed coordinates independent of every input value and every path outcome. -/
def scopedLiteralBudget : ResourcePool ClosedModel := literalQuantumAllowance + literalRemainder

private def keep (event : Resource.Event ClosedModel) : Prop :=
  event ≠ readoutLabel ∧ event ≠ zeroLabel

private lemma keep_gate (coordinate : AlgorithmGate.Coordinate) (amount : Nat) :
    (ResourcePool.singleton (model := ClosedModel) (.gate coordinate) amount).filter keep =
      ResourcePool.singleton (model := ClosedModel) (.gate coordinate) amount := by
  have kept : keep (.gate coordinate) := by
    constructor <;> intro impossible <;> cases impossible
  rw [ResourcePool.filter_literalSingleton, ite_eq_left kept]

private lemma filter_congr_explicit {Event : Type} {left right : Event → Prop}
    (leftTest : DecidablePred left) (rightTest : DecidablePred right)
    {pool : Multiset Event} (agrees : ∀ event ∈ pool, left event ↔ right event) :
    @Multiset.filter Event left leftTest pool = @Multiset.filter Event right rightTest pool :=
  @Multiset.filter_congr Event left right leftTest rightTest pool agrees

private lemma keep_other (pool : ResourcePool ClosedModel) :
    (AlgorithmGate.nonGateEnvelope pool).filter keep = pool.filter liveEvent := by
  unfold AlgorithmGate.nonGateEnvelope
  rw [Multiset.filter_filter]
  apply filter_congr_explicit
  intro event _
  exact and_comm

attribute [local irreducible] ResourcePool.singleton

private lemma clamped_eq :
    ResourcePool.singleton readoutLabel 215432 + (ResourcePool.singleton zeroLabel 854 +
      scopedEventAllowance.filter keep) = literalQuantumAllowance +
        threeRoundPool.filter liveEvent := by
  unfold scopedEventAllowance AlgorithmGate.gateEnvelope literalQuantumAllowance
  simp only [Multiset.filter_add, keep_gate, keep_other, add_assoc]

attribute [local irreducible] threeRoundPool literalRemainder literalQuantumAllowance

private lemma bound_keep {pool allowance : ResourcePool ClosedModel} (bounded : pool ≤ allowance)
    (measured : ResourcePool.count readoutLabel pool ≤ 215432)
    (prepared : ResourcePool.count zeroLabel pool ≤ 854) :
    pool ≤ ResourcePool.singleton readoutLabel 215432 +
      (ResourcePool.singleton zeroLabel 854 + allowance.filter keep) := by
  have actual := ResourcePool.replaceTwo_le pool allowance
    readoutLabel zeroLabel 215432 854 bounded measured prepared
  have restricted : allowance.filter
      (fun event => event ≠ readoutLabel ∧ event ≠ zeroLabel) = allowance.filter keep := by
    apply filter_congr_explicit
    exact fun _ _ => Iff.rfl
  rw [← restricted]
  exact actual

private lemma clamp {pool : ResourcePool ClosedModel} (bounded : pool ≤ scopedEventAllowance)
    (measured : ResourcePool.count readoutLabel pool ≤ 215432)
    (prepared : ResourcePool.count zeroLabel pool ≤ 854) : pool ≤ scopedLiteralBudget :=
  (bound_keep bounded measured prepared).trans
    (clamped_eq.trans_le (ResourcePool.add_mono (le_refl literalQuantumAllowance)
      three_round_remainder))

/-- No support, input-validity or favorable retry condition appears in the event bound. -/
lemma scoped_literal_events (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (input : CInputRef base (Input.shape 256 256))
    (path : (p256ScopedRetryRun base empty .empty input 3).code.Path) :
    (p256ScopedRetryRun base empty .empty input 3).code.resourcePool path ≤
      scopedLiteralBudget := by
  have caps := p256ScopedRetryRun_three_quantum_caps base empty .empty input
  exact clamp (p256ScopedRetryRun_events base empty input path)
    (caps.measurements path) (caps.preparations path)

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
