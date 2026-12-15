/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Distribution
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Probability
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Util.PMF

/-! # Exact fresh paid draw on each retained branch of a reused window bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma mapped_indicator_mass {Sample : Type} [Fintype Sample]
    (source : PMF Sample) (read : Sample → Bool) :
    (∑ sample, if read sample = true then (source sample).toReal else 0) =
      (source.map read true).toReal := by
  have identity :=
    (QuantumAlg.PMF.sum_map_toReal_mul source read
      (fun value : Bool => if value = true then 1 else 0)).symm.trans
      (QuantumAlg.PMF.sum_toReal_indicator (source.map read) true)
  have realIdentity := congrArg Complex.re identity
  simpa only [mul_ite, mul_one, mul_zero, Complex.re_sum, apply_ite,
    Complex.ofReal_re, Complex.zero_re] using realIdentity

private lemma independent_event_mass {Label Sample : Type} [Fintype Label] [Fintype Sample]
    {R : Register} (state : ExecutionState Label R)
    (source : PMF Sample) (read : Label × Sample → Bool) (law : PMF Bool)
    (each : ∀ entry, 0 < (state.block entry).mass →
      source.map (fun sample => read (entry, sample)) = law) :
    (((kernelChoice state (fun _ => source)).mapClassical read).block true).mass =
      state.mass * (law true).toReal := by
  rw [ExecutionState.mapClassical_block_mass]
  simp only [kernelChoice, weightBlock_mass]
  rw [Fintype.sum_prod_type, ExecutionState.mass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro entry _
  by_cases positive : 0 < (state.block entry).mass
  · have eventMass := mapped_indicator_mass source (fun sample => read (entry, sample))
    rw [each entry positive] at eventMass
    calc
      _ = (∑ sample, if read (entry, sample) = true then (source sample).toReal else 0) *
          (state.block entry).mass := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro sample _
        split_ifs <;> simp only [zero_mul]
      _ = _ := by rw [eventMass, mul_comm]
  · have zero : (state.block entry).mass = 0 :=
      le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg
    simp only [zero, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]

variable {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
  {services : ClassicalOracleModel}
  (witness : Input.Witness w scalarWidth)
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape w))
  (environment : (StoredWordInput.model services).Environment)

/-- For every selected caller and reference state, paid resampling has the original offset law. -/
private lemma restart_draw_event_mass {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (valid : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input))
    (event : CShape.Value (PointEquality.RawPointShape w) → Bool) :
    let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
    (((draw.execute environment Reference state).mapClassical
      (fun entry => event (entry.1.read (.storage raw.toCStorageRef)))).block true).mass =
      state.mass * (SmallOrder.Preparation.offsetEventLaw w scalarWidth witness event true).toReal
      := by
  obtain ⟨step, execution, correct⟩ := OffsetPoint.Runtime.into_sampleRecord
    (model := StoredWordInput.model services) (environment := environment) witness input raw
  dsimp only
  rw [execution Reference state, ExecutionState.executionState_mapClassical_comp]
  let observe (entry : (Store ctx × (services.HiddenState × History)) ×
      CShape.Value (.bits scalarWidth)) : Bool :=
    event ((step (entry.1.1, entry.1.2.1) entry.2).1.1.read (.storage raw.toCStorageRef))
  apply independent_event_mass state (BitWord.Random.uniformBits scalarWidth) observe
    (SmallOrder.Preparation.offsetEventLaw w scalarWidth witness event)
  intro entry active
  let order := entry.1.read (Input.orderRef input)
  have runtimeOrder : order.toNat = witness.instanceData.subgroupOrder :=
    Input.valid_order witness (valid entry active)
  have readback :
      (fun sample => observe (entry, sample)) =
        (fun sample => event (CShape.unpackEllipticCurvePoint w
          (OffsetPoint.Runtime.sampledPoint witness order sample))) := by
    funext sample
    unfold observe
    rw [correct (entry.1, entry.2.1) sample (valid entry active), Store.read_write_same]
  rw [readback]
  change (BitWord.Random.uniformBits scalarWidth).map (event ∘ fun sample =>
    CShape.unpackEllipticCurvePoint w (OffsetPoint.Runtime.sampledPoint witness order sample)) = _
  rw [← PMF.map_comp]
  rw [OffsetPoint.Runtime.Preparation.uniformBits_map_rawOffset witness order runtimeOrder]
  simp only [SmallOrder.Preparation.offsetEventLaw, PMF.map_comp, Function.comp_def]

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
