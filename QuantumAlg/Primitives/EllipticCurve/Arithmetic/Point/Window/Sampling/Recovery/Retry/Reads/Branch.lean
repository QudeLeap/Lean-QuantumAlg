/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Validity

/-! # Positive outputs from either fixed stored branch retain the same legal input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma selected_read_valid {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H]
    (state : State ctx R (model.HiddenState × H)) (select : Store ctx → Bool)
    (valid : Store ctx → Prop) (kept : ∀ entry, 0 < (state.block entry).mass → valid entry.1)
    (choice : Bool) (entry : Store ctx × (model.HiddenState × H))
    (positive : 0 < ((state.selectClassical (fun v => select v.1) choice).block entry).mass) :
    valid entry.1 := by
  have nonzero : (state.selectClassical (fun v => select v.1) choice).block entry ≠
      DensityOperator.zero _ := by
    intro zero
    rw [zero, DensityOperator.zero_mass] at positive
    exact (lt_irrefl _ positive).elim
  have same := ExecutionState.selectClassical_read_eq_of_block_ne_zero state
    (fun v => select v.1) choice entry nonzero
  have earlier : (state.selectClassical (fun v => select v.1) choice).block entry =
      state.block entry := by
    rw [ExecutionState.selectClassical_block state (fun v => select v.1) choice entry,
      ite_eq_left same]
  exact kept entry (earlier ▸ positive)

private def tagFalse {Hidden H L R : Type} (history : Hidden × (H × R)) :
    Hidden × (H × (L ⊕ R)) := (history.1, (history.2.1, Sum.inr history.2.2))

private def tagTrue {Hidden H L R : Type} (history : Hidden × (H × L)) :
    Hidden × (H × (L ⊕ R)) := (history.1, (history.2.1, Sum.inl history.2.2))

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.selectClassical

private lemma tagged_part_keeps_legal {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (environment : (StoredWordInput.model services).Environment)
    {shape : CShape} (original : CInputRef ctx shape) (valid : shape.Value → Prop)
    (code : Circuit (StoredWordInput.model services) ctx ctx)
    (keeps : Nearest.KeepsLegalInput code environment original valid)
    {R : Register} {H : Type} [Fintype H]
    (part : State ctx R (services.HiddenState × H))
    (retained : ∀ entry, 0 < (part.block entry).mass → valid (entry.1.read original))
    {Result : Type} [Fintype Result]
    (tag : services.HiddenState × (H × code.Path) → Result) :
    ∀ returned, 0 < (((code.execute environment R part).mapHistory tag).block returned).mass →
      valid (returned.1.read original) := by
  have observed := keeps R part retained
  exact Circuit.positive_store_mapHistory (code.execute environment R part) tag
    (fun store => valid (store.read original)) observed

private lemma branch_arm_support {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (environment : (StoredWordInput.model services).Environment)
    (flag : CInputRef ctx .bit) {shape : CShape}
    (original : CInputRef ctx shape) (valid : shape.Value → Prop)
    (first second : Circuit (StoredWordInput.model services) ctx ctx)
    (leftSupport : Nearest.KeepsLegalInput first environment original valid)
    (rightSupport : Nearest.KeepsLegalInput second environment original valid)
    {R : Register} {H : Type} [Fintype H]
    (state : State ctx R (services.HiddenState × H))
    (legal : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read original))
    (choice : Bool) :
    let part := state.selectClassical (fun entry => (entry.1.read flag).toBool) choice
    ∀ returned,
      0 < ((Circuit.conditionalClassicalPart environment first second choice part).block
        returned).mass → valid (returned.1.read original) := by
  let validStore := fun store : Store ctx => valid (store.read original)
  let part := state.selectClassical (fun entry => (entry.1.read flag).toBool) choice
  have retained : ∀ entry, 0 < (part.block entry).mass → validStore entry.1 :=
    selected_read_valid (model := StoredWordInput.model services) (ctx := ctx) (R := R) (H := H)
      state (fun store => (store.read flag).toBool) validStore legal choice
  change ∀ returned, 0 < ((Circuit.conditionalClassicalPart environment first second choice
    part).block returned).mass → validStore returned.1
  cases choice with
  | false =>
      exact tagged_part_keeps_legal environment original valid second rightSupport
        part retained (tagFalse (L := first.Path))
  | true =>
      exact tagged_part_keeps_legal environment original valid first leftSupport
        part retained (tagTrue (R := second.Path))

private lemma rejected_block_zero {Label : Type} [Fintype Label] {R : Register}
    (state : ExecutionState Label R) (entry : Label) (condition : Prop)
    (valid : 0 < (state.block entry).mass → condition) (bad : ¬condition) :
    state.block entry = DensityOperator.zero R :=
  DensityOperator.eq_zero_of_mass_eq_zero (state.block entry) (le_antisymm
    (le_of_not_gt fun positive => bad (valid positive)) (DensityOperator.mass_nonneg _))

private lemma zero_density_fibers {R : Register}
    (branch : Bool → DensityOperator R)
    (vanishes : ∀ choice, branch choice = DensityOperator.zero R) :
    (∑ choice, (branch choice).matrix) = (DensityOperator.zero R).matrix := by
  simp only [vanishes, DensityOperator.zero_matrix, Finset.sum_const_zero]

private lemma ifBit_keeps_legal {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (environment : (StoredWordInput.model services).Environment)
    (flag : CInputRef ctx .bit) {shape : CShape}
    (original : CInputRef ctx shape) (valid : shape.Value → Prop)
    (first second : Circuit (StoredWordInput.model services) ctx ctx)
    (leftSupport : Nearest.KeepsLegalInput first environment original valid)
    (rightSupport : Nearest.KeepsLegalInput second environment original valid) :
    Nearest.KeepsLegalInput (.ifBit flag first second) environment original valid := by
  intro R H _ state legal returned positive
  let select := fun store : Store ctx => (store.read flag).toBool
  by_contra wrong
  have support := branch_arm_support environment flag original valid first second
    leftSupport rightSupport state legal
  have zero (choice : Bool) :
      ((Circuit.conditionalClassicalPart environment first second choice
        (state.selectClassical (fun entry => select entry.1) choice)).block returned) =
          DensityOperator.zero (ctx.register.prod R) :=
    let sliced := state.selectClassical (fun entry => select entry.1) choice
    let arm := Circuit.conditionalClassicalPart environment first second choice sliced
    rejected_block_zero arm returned (valid (returned.1.read original))
      (support choice returned) wrong
  have empty : ((Circuit.ifBit flag first second).execute environment R state).block returned =
      DensityOperator.zero _ := by
    let branch (choice : Bool) :=
      (Circuit.conditionalClassicalPart environment first second choice
        (state.selectClassical (fun entry => select entry.1) choice)).block returned
    have matrix := Circuit.execute_ifBit_classical_block environment flag first second
      state returned
    exact DensityOperator.ext (matrix.trans (zero_density_fibers branch zero))
  rw [empty, DensityOperator.zero_mass] at positive
  exact (lt_irrefl _ positive).elim

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
