/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Zero
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Core.Execution.Basis.Seeded.Conditional
import all QuantumAlg.Core.Execution.Preparation.Empty
import all QuantumAlg.Core.Execution.Preparation.Seed
import all QuantumAlg.Core.Execution.Prepared.LayoutAgreement

/-! # Zero on the complete owned bank in all branches of the fixed-prime retry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

private lemma zero_on_owned_bank {count : Nat} (ctx : RuntimeCtx .quantum) (key : StorageKey)
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) (empty : ctx.systemCount = 0)
    (same : layout.wires = (ctx.addOwnedLayout key layout fresh disjoint).quantumLayout.wires) :
    preparedEmptyBasisEquiv ctx key layout fresh disjoint empty
      (BasisPreparation.zero layout).value =
        zeroBank (ctx.addOwnedLayout key layout fresh disjoint) := by
  rw [preparedEmptyBasisEquiv_eq_basisOfEqualWires ctx key layout fresh disjoint empty same]
  let post := (ctx.addOwnedLayout key layout fresh disjoint).quantumLayout
  funext wire
  obtain ⟨i, rfl⟩ := (positionsOfEqualWires layout post same).surjective wire
  apply Fin.ext
  exact basisOfEqualWires_value layout post same (BasisPreparation.zero layout).value i

private lemma seed_empty_input {ctx : RuntimeCtx .quantum} {R : Register} {H : Type} [Fintype H]
    (none : ctx.systemCount = 0) (seed : ctx.register.Index) (state : State ctx R H) :
    BasisSeeded.Holds seed state := by
  intro store left right leftRef rightRef
  rw [emptyContextBasis_unique ctx none left seed, emptyContextBasis_unique ctx none right seed]
  exact (ite_eq_left ⟨rfl, rfl⟩).symm

private lemma seed_decision {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H] (env : model.Environment) (first : Circuit model pre mid)
    (flag : CInputRef mid .bit) (yes no : Circuit model mid post)
    (seed : post.register.Index) (state : State pre R (model.HiddenState × H))
    (left : ∀ part : State mid R (model.HiddenState × (H × first.Path)),
      BasisSeeded.Holds seed (yes.execute env R part))
    (right : ∀ part : State mid R (model.HiddenState × (H × first.Path)),
      BasisSeeded.Holds seed (no.execute env R part)) :
    BasisSeeded.Holds seed ((first.seq (.ifBit flag yes no)).execute env R state) :=
  BasisSeeded.seq first (.ifBit flag yes no) env seed state
    (BasisSeeded.ifBit flag yes no env seed (first.execute env R state) left right)

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) {services : ClassicalOracleModel}
  (reflection : WindowReflection w)
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape w s))
  {R : Register} {H : Type} [Fintype H]

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma scan_zero (state : State (scanContext base w s) R (services.HiddenState × H)) :
    BasisSeeded.Holds (zeroBank (finalContext base w s empty))
      ((scanTail base w s empty services).execute environment R state) := by
  let rows := SmallOrder.Preparation.windowBaseCount s
  let ctx := scanContext base w s
  let key := Factory.Prepared.bankKey base w s rows
  let layout := (Factory.Prepared.layout w).toQuantum
  let disjoint := Factory.Prepared.bank_disjoint base w s rows empty
  have none : ctx.systemCount = 0 :=
    congrArg List.length (Factory.Prepared.classicalEmpty base w s rows empty)
  have same := Factory.Prepared.sameWires base w s rows empty
  have bank := Circuit.prepareZero_empty_seeded key layout ctx.canonicalFreshKey_fresh disjoint
    none environment state
  rw [zero_on_owned_bank ctx key layout ctx.canonicalFreshKey_fresh disjoint none same] at bank
  exact checked_small_zero environment w s (scanBank base w s empty services)
    (Factory.Prepared.transport base w s rows empty) (scanOutput base w s) state bank

private lemma measured_zero (later : Nat)
    (state : State (scanContext base w s) R (services.HiddenState × H)) :
    BasisSeeded.Holds (zeroBank (finalContext base w s empty))
      ((measuredTail base w s empty params within odd nontrivial services reflection input
        later).execute environment R state) := by
  let rows := SmallOrder.Preparation.windowBaseCount s
  let load := Factory.Prepared.prepareAndLoad base w s rows empty services
  let borrowed := originalPreparedRead base w s empty input
  let step := scopedFirstStep base w s empty params within odd nontrivial services reflection
  let pending := scopedPaidRetry base w s empty params within odd nontrivial services
    reflection input
  exact checked_positive_zero environment (checkedOpening load borrowed step) pending
    (Factory.Prepared.layout w) (retryPhysicalWires base w s empty)
    (retryResetResult base w s empty) (retryVerification base w s empty) later state

/-- The invariant holds on the two syntax branches even without an input promise. -/
private lemma hybrid_all_outputs_zero (rounds : Nat)
    (state : State base R (services.HiddenState × H)) :
    let run := hybridRun base w s empty params within odd nontrivial services reflection
      input rounds
    BasisSeeded.Holds (zeroBank (sparseRetryOutputContext base w s empty rounds))
      (run.code.execute environment R state) := by
  cases rounds with
  | zero =>
    have none : base.systemCount = 0 := congrArg List.length empty
    have seed := seed_empty_input none (zeroBank base) state
    exact BasisSeeded.retain (model := StoredWordInput.model services)
      environment (zeroBank base) state seed base.canonicalFreshKey
      (retryOutputShape s) base.canonicalFreshKey_fresh
  | succ later =>
    let tested := testedOrder base w s services input
    let flag := scanFlag base w s
    let small := scanTail base w s empty services
    let large := measuredTail base w s empty params within odd nontrivial services reflection
      input later
    let seed := zeroBank (finalContext base w s empty)
    exact seed_decision (model := StoredWordInput.model services) environment tested flag
      small large seed state (scan_zero base w s empty environment)
      (measured_zero base w s empty params within odd nontrivial reflection environment input later)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
