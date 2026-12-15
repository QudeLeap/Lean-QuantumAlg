/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.MemberThenMeasuredSuffixReference

/-! # Actual outcome weights after literal Ekerå–Håstad dispatch, pack, and reload -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx)

private abbrev onPacked (cells : Readouts N ctx) (destination : Packed N ctx)
    (store : Store ctx) (basis : ctx.register.Index) : Store ctx :=
  RuntimeRound.packedBasisStore (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    wires cells destination store basis

private lemma rounded_reference (parameter : Parameter N ctx) (cells : Readouts N ctx)
    (destination : Packed N ctx) (environment : RuntimeRound.Fixed.model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History))
    (original : Store ctx) (leftRef rightRef : Reference.Index) :
    let selected := Circuit.ProductFieldCases.code parameter (arm N wires)
    let reached := selected.execute environment Reference state
    let output := (round N wires parameter cells destination).execute environment Reference state
    (∑ basis : ctx.register.Index,
      (output.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
        (basis, leftRef) (basis, rightRef)) =
      ExecutionState.referenceFiberSum reached
        (fun entry basis => if onPacked N wires cells destination entry.1 basis = original
          then 1 else 0) leftRef rightRef := by
  intro selected reached output
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let seed := (RuntimePlacement.basisEquiv m ell width wires).symm
    (ShortDLP.CompiledMAU.reloadLabel m ell width N)
  let coefficient (stored : Store ctx) (leftRef rightRef : Reference.Index) :=
    ExecutionState.referenceFiberSum reached
      (fun entry basis => if onPacked N wires cells destination entry.1 basis = stored
        then 1 else 0) leftRef rightRef
  have exactEntry (stored : Store ctx) (left right : ctx.register.Index)
      (first second : Reference.Index) :
      (output.filterClassical (fun entry => entry.1 = stored)).quantumMarginal.matrix
        (left, first) (right, second) =
        NormalizedVector.ket (R := ctx.register) seed left * coefficient stored first second *
          star (NormalizedVector.ket (R := ctx.register) seed right) :=
    RuntimeRound.Fixed.member_then_measuredSuffix_store_reference_entry m ell width
      wires N selected cells destination environment state stored left right first second
  have seeded := BasisSeeded.of_entries seed output coefficient exactEntry
  refine (BasisSeeded.reference_entry seed output seeded original leftRef rightRef).trans
    ((exactEntry original seed seed leftRef rightRef).trans ?_)
  have atSeed : NormalizedVector.ket (R := ctx.register) seed seed = 1 :=
    (NormalizedVector.ket_apply seed seed).trans (ite_eq_left rfl)
  simp only [atSeed, one_mul, star_one, mul_one, coefficient]

/-- A final Store weight is read on the actual measured and packed basis Store. -/
lemma round_referenceFiberSum (parameter : Parameter N ctx) (cells : Readouts N ctx)
    (destination : Packed N ctx) (environment : RuntimeRound.Fixed.model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History))
    (weight : Store ctx → ℂ) (leftRef rightRef : Reference.Index) :
    let selected := Circuit.ProductFieldCases.code parameter (arm N wires)
    let reached := selected.execute environment Reference state
    let output := (round N wires parameter cells destination).execute environment Reference state
    ExecutionState.referenceFiberSum output (fun entry _ => weight entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum reached
        (fun entry basis => weight (onPacked N wires cells destination entry.1 basis))
        leftRef rightRef := by
  intro selected reached output
  refine (BasisSeeded.fiber_store_blocks output
    (fun store _ => weight store) leftRef rightRef).trans ?_
  rw [Finset.sum_comm]
  have stores :
      (∑ original : Store ctx, ∑ basis : ctx.register.Index, weight original *
        (output.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          (basis, leftRef) (basis, rightRef)) =
      ∑ original : Store ctx, weight original * ExecutionState.referenceFiberSum reached
        (fun entry basis => if onPacked N wires cells destination entry.1 basis = original
          then 1 else 0) leftRef rightRef := by
    apply Finset.sum_congr rfl
    intro original _
    rw [← Finset.mul_sum]
    exact congrArg (fun coefficient : ℂ => weight original * coefficient)
      (rounded_reference N wires parameter cells destination environment state original
        leftRef rightRef)
  refine stores.trans ?_
  simp only [ExecutionState.referenceFiberSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro basis _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
