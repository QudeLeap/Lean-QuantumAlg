/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Probability
import all QuantumAlg.Util.PMF.FiniteWeights

/-! # Weighted observations of the actual paid offset

Singleton events from the same preparation record determine the entire
finite offset marginal. The weighted law still observes the stored offset
on that record, with no additional preparation or sampling.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma expectation_by_value {Record Value : Type} [Fintype Record] [Fintype Value]
    (label : Record → Value) (mass : Record → Real) (payoff : Value → Real) :
    (∑ entry, mass entry * payoff (label entry)) =
      ∑ value, (∑ entry, if label entry = value then mass entry else 0) * payoff value := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma mapped_indicator_mass {A B : Type} (law : PMF A) (label : A → B) (value : B) :
    (law.map (fun entry => decide (label entry = value))) true = (law.map label) value := by
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro entry
  by_cases same : label entry = value
  · simp [same]
  · simp [same, Ne.symm same]

private lemma mapped_payoff {A B : Type} [Fintype A] [Fintype B]
    (law : PMF A) (label : A → B) (payoff : B → Real) :
    (∑ value, ((law.map label) value).toReal * payoff value) =
      ∑ index, (law index).toReal * payoff (label index) := by
  have actual := QuantumAlg.PMF.sum_map_toReal_mul law label
    (fun value => (payoff value : Complex))
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] using
    congrArg Complex.re actual

private lemma payoffs_from_events {Record Index Value : Type}
    [Fintype Record] [Fintype Index] [Finite Value]
    (read : Record → Value) (mass : Record → Real) (law : PMF Index) (label : Index → Value)
    (total : Real) (payoff : Value → Real)
    (events : ∀ value, (∑ saved, if decide (read saved = value) = true then mass saved else 0) =
      total * ((law.map (fun point => decide (label point = value))) true).toReal) :
    (∑ saved, mass saved * payoff (read saved)) =
      total * ∑ index, (law index).toReal * payoff (label index) := by
  let : Fintype Value := Fintype.ofFinite Value
  have singleton (value : Value) :
      (∑ saved, if read saved = value then mass saved else 0) =
        total * ((law.map label) value).toReal := by
    have measured := events value
    rw [mapped_indicator_mass] at measured
    simpa only [decide_eq_true_eq] using measured
  rw [expectation_by_value]
  simp_rw [singleton]
  rw [← mapped_payoff law label payoff, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

/-- Payoffs on the exact stored offset are averaged against the original paid remainder law. -/
lemma canonical_code_large_offset_weighted_mass
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : Input.Witness width scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Input.Context.pre .quantum width scalarWidth) Reference
      (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (payoff : CShape.Value (PointEquality.RawPointShape width) → Real) :
    let base := Input.Context.pre .quantum width scalarWidth
    let count := SmallOrder.Preparation.windowBaseCount scalarWidth
    let empty := Input.Context.quantumWires .quantum width scalarWidth
    let actual := code base width scalarWidth count empty services
      (Input.Context.reference .quantum width scalarWidth)
    let returned := actual.execute environment Reference state
    let raw := fun index : Fin (witness.instanceData.subgroupOrder - 1) =>
      OffsetPoint.Runtime.Preparation.rawOffset witness (1 + index.val)
    let law := ModuloSamplerProbe.moduloPMF (2 ^ scalarWidth)
      (witness.instanceData.subgroupOrder - 1)
      (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
      (by have := witness.order_le_capacity; omega)
    (∑ record, (returned.block record).mass *
        payoff (record.1.read (offsetRead base width scalarWidth count empty))) =
      state.mass * ∑ index, (law index).toReal * payoff (raw index) := by
  intro base count empty actual returned raw law
  let ref := offsetRead base width scalarWidth count empty
  apply payoffs_from_events (fun record => record.1.read ref)
    (fun record => (returned.block record).mass) law raw state.mass payoff
  intro value
  exact canonical_code_large_offset_event_mass width scalarWidth services witness
    environment Reference state validInput large (fun point => decide (point = value))

end

end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
