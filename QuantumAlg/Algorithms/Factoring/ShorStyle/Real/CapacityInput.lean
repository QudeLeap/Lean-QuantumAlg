/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Model
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Core.Algorithm.AlgorithmRun
public import QuantumAlg.Util.NumberTheory.Factoring
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Success
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Borrowed.NoQuantum
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Store

/-! # The original modulus is a borrowed stored input for the actual capacity Shor run -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput

open Execution Canonical Canonical.DeclaredSource.Runtime

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The declared mathematical modulus and factors characterize admissible input and success. -/
public structure Witness (width : Nat) where
  /-- The mathematical modulus represented by the original borrowed word. -/
  modulus : Nat
  /-- The two unknown factors occur only in the specification. -/
  factors : NumberTheory.Factoring.SemiprimeFactorModel modulus
  /-- The original modular exponentiation interpretation requires positive modulus. -/
  modulusPositive : 0 < modulus
  /-- The original modulus is representable at the public register capacity. -/
  fits : modulus ≤ 2 ^ width

private abbrev emptyCtx : RuntimeCtx .quantum := RuntimeCtx.empty

/-- The actual caller owns one full-capacity stored modulus, including the top endpoint bit. -/
public def pre (width : Nat) : RuntimeCtx .quantum :=
  emptyCtx.addBorrowedInput emptyCtx.canonicalFreshKey (.unsignedWord (width + 1))
    emptyCtx.canonicalFreshKey_fresh

private lemma noQuantum (width : Nat) : (pre width).quantumWires = [] := rfl

private lemma noBorrowedQuantum (width : Nat) : (pre width).borrowedQuantumWires = [] := rfl

/-- This real structural input is lifted into every executed sampler and verifier. -/
public def modulusRef (width : Nat) : CInputRef (pre width) (.unsignedWord (width + 1)) :=
  .storage (CStorageRef.borrowedInputHead emptyCtx emptyCtx.canonicalFreshKey
    (.unsignedWord (width + 1)) emptyCtx.canonicalFreshKey_fresh)

private lemma bounds {width : Nat} (witness : Witness width) :
    DeclaredSource.RegisterBounds witness.modulus width :=
  ⟨witness.modulusPositive, witness.fits⟩

/-- One actual declared oracle interprets the same mathematical modulus at this width. -/
public def sourceEnvironment {width : Nat} (witness : Witness width) :
    (ExecutionModel.quantum AlgorithmGate.model
      (DeclaredSource.model width (2 * width)) BitWord.model .empty).Environment :=
  CapacityQuery.environment (bounds witness)

/-- Legal source interpretation and the actual modulus in every supported caller block. -/
public def valid {width : Nat}
    (environment : (ExecutionModel.quantum AlgorithmGate.model
      (DeclaredSource.model width (2 * width)) BitWord.model .empty).Environment)
    (witness : Witness width) (caller : ExecutionState (Store (pre width)) (pre width).register) :
    Prop :=
  environment = CapacityQuery.environment (bounds witness) ∧
    ∀ store, 0 < (caller.block store).mass →
      (store.read (modulusRef width)).toNat = witness.modulus

/-- An accepted result is either of the two declared prime factors. -/
public def accepts {width : Nat} (witness : Witness width)
    (output : CShape.Value (.option (.unsignedWord width))) : Prop :=
  CapacityLoop.AcceptedFactor witness.factors output

private lemma supported_modulus {width : Nat} {Reference : Register} (witness : Witness width)
    (environment : (CapacityQuery.model width).Environment)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState) :
    ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (modulusRef width)).toNat = witness.modulus := by
  intro entry present
  apply legal.2 entry.1
  rw [Input.localState_block_mass]
  exact (ExecutionState.mapClassical_block_mass_pos_iff original.state Prod.fst entry.1).2
    ⟨entry, rfl, present⟩

private lemma modulus_read_injective (width : Nat) :
    Function.Injective (fun store : Store (pre width) => (store.read (modulusRef width)).toNat) :=
  by
  intro first second same
  rcases first with ⟨first⟩
  rcases second with ⟨second⟩
  change CShape.Word (width + 1) × Unit at first second
  rcases first with ⟨first, firstEnd⟩
  rcases second with ⟨second, secondEnd⟩
  cases firstEnd
  cases secondEnd
  cases first with
  | unsignedWord first =>
    cases second with
    | unsignedWord second =>
      have equal : first = second := Fin.ext same
      cases equal
      rfl

/-- Every admissible public input has at most one supported local label and empty service state. -/
lemma positive_blocks_share_label {width : Nat} {Reference : Register} (witness : Witness width)
    (environment : (CapacityQuery.model width).Environment)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState)
    (first second : Store (pre width) × (CapacityQuery.model width).HiddenState)
    (firstPresent : 0 < (original.state.block first).mass)
    (secondPresent : 0 < (original.state.block second).mass) : first = second := by
  have words := supported_modulus witness environment original legal
  refine Prod.ext (modulus_read_injective width ((words first firstPresent).trans
    (words second secondPresent).symm)) ?_
  exact @Subsingleton.elim Unit inferInstance first.2 second.2

/-- Execute exactly the signed capacity circuit, reading the same original borrowed modulus. -/
def run (width : Nat) (positive : 0 < width) (target : Real) :=
  CapacityMachine.run (pre width) (noQuantum width) width positive (modulusRef width) target

/-- The retained source guarantee holds on the actual complete relational output. -/
lemma run_success (width : Nat) (positive : 0 < width) (target : Real)
    (targetPositive : 0 < target) {Reference : Register}
    (environment : (CapacityQuery.model width).Environment) (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState) :
    ENNReal.ofReal (1 - target) ≤
      ((run width positive target).relationalDistribution environment original).toOuterMeasure
        {pair | CapacityLoop.AcceptedFactor witness.factors pair.2} := by
  have represented := supported_modulus witness environment original legal
  have source := legal.1
  subst environment
  have outputProjection :
      ((run width positive target).relationalDistribution
        (CapacityQuery.environment (bounds witness)) original).toOuterMeasure
          {pair | CapacityLoop.AcceptedFactor witness.factors pair.2} =
      ((run width positive target).outputDistribution
        (CapacityQuery.environment (bounds witness)) original).toOuterMeasure
          {value | CapacityLoop.AcceptedFactor witness.factors value} := by
    simp only [AlgorithmRun.relationalDistribution, AlgorithmRun.outputDistribution,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [outputProjection]
  exact CapacityMachine.output_success_ge (pre width) (noQuantum width) witness.factors
    (bounds witness) positive (modulusRef width) target targetPositive original represented

/-- The true run restores the borrowed modulus and its complete original reference correlations. -/
lemma run_restores (width : Nat) (positive : 0 < width) (target : Real)
    {Reference : Register} (environment : (CapacityQuery.model width).Environment)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference) :
    (run width positive target).RestoresBorrowed environment original :=
  (run width positive target).restoresBorrowed_of_noBorrowedQuantum
    (environment := environment) (noBorrowedQuantum width) original

end

end QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput
