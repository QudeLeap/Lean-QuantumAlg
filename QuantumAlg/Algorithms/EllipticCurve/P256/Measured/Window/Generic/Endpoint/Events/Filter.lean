/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Basis

/-! # Separate the five bounded quantum coordinates from the remaining event pool -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open ResourcePool (filter_literalSingleton filter_literalScale)

noncomputable section

private abbrev readoutLabel : Resource.Event ClosedModel := .measurement (2 : ℕ+)
private abbrev zeroLabel : Resource.Event ClosedModel := .preparation (2 : ℕ+)

private def liveEvent (event : Resource.Event ClosedModel) : Prop :=
  AlgorithmGate.nonGateEvent event ∧ event ≠ readoutLabel ∧ event ≠ zeroLabel

attribute [local instance] Classical.propDecidable

private lemma dropGate (coordinate : AlgorithmGate.Coordinate) (count : Nat) :
    (ResourcePool.singleton (model := ClosedModel) (.gate coordinate) count).filter liveEvent =
      0 := by
  have excluded : ¬ liveEvent (.gate coordinate) := fun retained => retained.1
  rw [filter_literalSingleton, ite_eq_right excluded]

private lemma dropMeasurement :
    (ResourcePool.singleton readoutLabel).filter liveEvent = 0 := by
  have excluded : ¬ liveEvent readoutLabel := fun retained => retained.2.1 rfl
  rw [filter_literalSingleton, ite_eq_right excluded]

private lemma live_classicalOperation (label : Resource.ClassicalOpLabel) :
    liveEvent (.classicalOperation label) := by
  unfold liveEvent
  refine ⟨True.intro, ⟨?_, ?_⟩⟩
  · intro impossible
    cases impossible
  · intro impossible
    cases impossible

private lemma drop_gateEnvelope (single cnot toffoli : Nat) :
    (AlgorithmGate.gateEnvelope BitWord.model .empty single cnot toffoli).filter liveEvent = 0 := by
  unfold AlgorithmGate.gateEnvelope
  simp only [Multiset.filter_add, dropGate, add_zero]

private lemma drop_scale (event : Resource.Event ClosedModel) (excluded : ¬ liveEvent event)
    (amount : Nat) : (amount • ResourcePool.singleton event).filter liveEvent = 0 := by
  change (ResourcePool.scale amount (ResourcePool.singleton event)).filter liveEvent = 0
  rw [filter_literalScale, filter_literalSingleton, ite_eq_right excluded]
  exact nsmul_zero amount

private lemma drop_gateScale (gate : AlgorithmGate.Coordinate) (amount : Nat) :
    (amount • ResourcePool.singleton (model := ClosedModel) (.gate gate)).filter
      liveEvent = 0 := by
  have excluded : ¬ liveEvent (.gate gate) := fun retained => retained.1
  exact drop_scale (.gate gate) excluded amount

private lemma drop_readoutScale (amount : Nat) :
    (amount • ResourcePool.singleton readoutLabel).filter liveEvent = 0 :=
  drop_scale readoutLabel (fun retained => retained.2.1 rfl) amount

private lemma keep_classical (label : Resource.ClassicalOpLabel) (count : Nat) :
    (ResourcePool.singleton (model := ClosedModel) (.classicalOperation label) count).filter
      liveEvent =
        ResourcePool.singleton (model := ClosedModel) (.classicalOperation label) count := by
  have kept : liveEvent (.classicalOperation label) := live_classicalOperation label
  rw [filter_literalSingleton, ite_eq_left kept]

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
