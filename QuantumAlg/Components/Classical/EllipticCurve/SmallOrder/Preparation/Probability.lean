/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.Retained.Execution
import all QuantumAlg.Core.Execution.Random.Kernel
import all QuantumAlg.Util.PMF.FiniteWeights

/-! # Original modulo sampler event data and actual canonical classical preparation mass. -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
open Execution
noncomputable section

def offsetEventLaw
    (width scalarWidth : Nat) (witness : EllipticCurve.Input.Witness width scalarWidth)
    (event : CShape.Value (PointEquality.RawPointShape width) → Bool) : PMF Bool :=
  (ModuloSamplerProbe.moduloPMF (2 ^ scalarWidth)
    (witness.instanceData.subgroupOrder - 1)
    (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
    (by have := witness.order_le_capacity; omega)).map
      (fun index => event (OffsetPoint.Runtime.Preparation.rawOffset witness (1 + index.val)))

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The sampled law is independent of the caller's context, table count and input port. -/
lemma code_large_offset_event_mass
    {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat} (count : Nat)
    (services : ClassicalOracleModel) (witness : EllipticCurve.Input.Witness width scalarWidth)
    (input : CInputRef ctx (EllipticCurve.Input.shape width scalarWidth))
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      EllipticCurve.Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (event : CShape.Value (PointEquality.RawPointShape width) → Bool) :
    let actual := SmallOrder.Preparation.code
      (model := EncodedBit.StoredWordInput.model services) count input
    let returned := actual.execute environment Reference state
    (∑ record, if event (record.1.read
      (SmallOrder.Preparation.offsetRead ctx width scalarWidth count)) = true
      then (returned.block record).mass else 0) =
      state.mass * (offsetEventLaw width scalarWidth witness event true).toReal := by
  let law := offsetEventLaw width scalarWidth witness event
  obtain ⟨step, equation, _correct, distribution⟩ :=
    SmallOrder.Preparation.code_large_sampleRecord
      (model := EncodedBit.StoredWordInput.model services) count witness input environment large
  dsimp only
  change _ = state.mass * (law true).toReal
  have actual := equation Reference state validInput
  rw [← ExecutionState.mapClassical_block_mass]
  change ((((SmallOrder.Preparation.code
    (model := EncodedBit.StoredWordInput.model services) count input).execute
      environment Reference state).mapClassical
      (fun record => event (record.1.read
        (SmallOrder.Preparation.offsetRead ctx width scalarWidth count)))).block true).mass =
      state.mass * (law true).toReal
  have cast_mass {C : Type} [Fintype C] {R S : Register}
      (same : R = S) (mixed : ExecutionState C (R.prod Reference)) (record : C) :
      ((Eq.mp (congrArg
        (fun register : Register => ExecutionState C (register.prod Reference)) same)
        mixed).block record).mass = (mixed.block record).mass := by
    cases same
    rfl
  rw [actual, RetainedCells.mapClassical_register_transport
    (Reference := Reference) (first := Classical.decEq _)
    (h := (SmallOrder.Preparation.post_register ctx width scalarWidth count).symm),
    cast_mass (same :=
      (SmallOrder.Preparation.post_register ctx width scalarWidth count).symm),
    ExecutionState.executionState_mapClassical_comp_instances,
    ExecutionState.mapClassical_block_mass]
  simp only [Function.comp_def, kernelChoice, weightBlock_mass]
  rw [Fintype.sum_prod_type, ExecutionState.mass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro before _
  by_cases positive : 0 < (state.block before).mass
  · let observed : CShape.Value (.bits scalarWidth) → Bool := fun sample =>
      event ((step (before.1, before.2.1) sample).1.1.read
        (SmallOrder.Preparation.offsetRead ctx width scalarWidth count))
    have sameLaw : (BitWord.Random.uniformBits scalarWidth).map observed = law := by
      have mapped := congrArg
        (fun measure : PMF (CShape.Value (PointEquality.RawPointShape width)) => measure.map event)
        (distribution (before.1, before.2.1) (validInput before positive))
      simpa only [observed, law, offsetEventLaw, PMF.map_comp, Function.comp_def] using mapped
    have eventMass :
        (∑ sample : CShape.Value (.bits scalarWidth),
          if observed sample = true then (BitWord.Random.uniformBits scalarWidth sample).toReal
          else 0) = (law true).toReal := by
      have identity :=
        (QuantumAlg.PMF.sum_map_toReal_mul (BitWord.Random.uniformBits scalarWidth) observed
          (fun value : Bool => if value = true then 1 else 0)).symm.trans
            (QuantumAlg.PMF.sum_toReal_indicator
              ((BitWord.Random.uniformBits scalarWidth).map observed) true)
      rw [sameLaw] at identity
      have realIdentity := congrArg Complex.re identity
      simpa only [mul_ite, mul_one, mul_zero, Complex.re_sum, apply_ite,
        Complex.ofReal_re, Complex.zero_re] using realIdentity
    calc
      _ = (∑ sample : CShape.Value (.bits scalarWidth),
            if observed sample = true then (BitWord.Random.uniformBits scalarWidth sample).toReal
            else 0) * (state.block before).mass := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro sample _
          dsimp only [observed]
          split_ifs <;> simp only [zero_mul]
      _ = (state.block before).mass * (law true).toReal := by
          rw [eventMass, mul_comm]
  · have zeroMass : (state.block before).mass = 0 :=
      le_antisymm (le_of_not_gt positive) (state.block before).mass_nonneg
    simp only [zeroMass, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]

lemma canonical_large_offset_event_mass
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : EllipticCurve.Input.Witness width scalarWidth)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (EllipticCurve.Input.Context.pre .quantum width scalarWidth) Reference
      (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      EllipticCurve.Input.valid witness (entry.1.read
        (EllipticCurve.Input.Context.reference .quantum width scalarWidth)))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (event : CShape.Value (PointEquality.RawPointShape width) → Bool) :
    let actual := SmallOrder.Preparation.canonicalRun
      (model := EncodedBit.StoredWordInput.model services) width scalarWidth
    let returned := actual.code.execute environment Reference state
    (∑ record, if event (record.1.read
      (SmallOrder.Preparation.offsetRead
        (EllipticCurve.Input.Context.pre .quantum width scalarWidth)
        width scalarWidth (SmallOrder.Preparation.windowBaseCount scalarWidth))) = true
      then (returned.block record).mass else 0) =
      state.mass * (((ModuloSamplerProbe.moduloPMF (2 ^ scalarWidth)
        (witness.instanceData.subgroupOrder - 1)
        (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
        (by have := witness.order_le_capacity; omega)).map
          (fun index => event (OffsetPoint.Runtime.Preparation.rawOffset witness
            (1 + index.val)))) true).toReal :=
  code_large_offset_event_mass (SmallOrder.Preparation.windowBaseCount scalarWidth)
    services witness (EllipticCurve.Input.Context.reference .quantum width scalarWidth)
    environment Reference state validInput large event

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
