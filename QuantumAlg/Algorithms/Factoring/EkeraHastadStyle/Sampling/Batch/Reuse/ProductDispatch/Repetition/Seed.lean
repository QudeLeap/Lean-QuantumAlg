/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Seed
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResetReload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed

/-! # Original complete reuse seed through actual literal chronological execution -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def seed {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx) :
    ctx.register.Index :=
  (RuntimePlacement.basisEquiv (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wires).symm
    (ShortDLP.CompiledMAU.reloadLabel (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N)

private lemma endWires {ctx : RuntimeCtx .quantum} (N : Nat)
    (wires : BankWires N ctx) (count : Nat) : BankWires N (context N ctx count) :=
  (RuntimeResults.shortDLP_runtimeResults_wires
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx count).trans wires

private lemma round_seeded {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx) (destination : Packed N ctx)
    (environment : RuntimeRound.Fixed.model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History)) :
    BasisSeeded.Holds (seed N wires)
      ((round N wires parameter cells destination).execute environment Reference state) := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let dispatch : Circuit RuntimeRound.Fixed.model ctx ctx :=
    Circuit.ProductFieldCases.code parameter (arm N wires)
  let measure : Circuit RuntimeRound.Fixed.model ctx ctx :=
    Circuit.measurementSequence (RuntimeRound.Fixed.readouts m ell width wires cells)
  let pack : Circuit RuntimeRound.Fixed.model ctx ctx :=
    BitWord.instruction (RuntimeRound.Fixed.packing m ell width cells destination)
  let restart : Circuit RuntimeRound.Fixed.model ctx ctx :=
    RuntimeRound.Fixed.resetReload m ell width wires N
  let dispatched := dispatch.execute environment Reference state
  let measured := measure.execute environment Reference dispatched
  let packed := pack.execute environment Reference measured
  have resetSeed := BasisSeeded.of_entries (seed N wires)
    (restart.execute environment Reference packed)
    (fun original leftRef rightRef => ∑ basis : ctx.register.Index,
      (packed.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
        (basis, leftRef) (basis, rightRef))
    (RuntimeRound.shortDLP_runtimeResetReload_store_entry (environment := environment)
      m ell width wires N packed)
  have afterPack := BasisSeeded.seq (environment := environment) pack restart _ measured resetSeed
  have afterMeasure := BasisSeeded.seq (environment := environment)
    measure (pack.seq restart) _ dispatched afterPack
  exact BasisSeeded.seq (environment := environment) dispatch (measure.seq (pack.seq restart)) _
    state afterMeasure

/-- Every chronological round count preserves the original seed on all complete final blocks. -/
lemma codeFrom_seeded (N : Nat) (environment : RuntimeRound.Fixed.model.Environment) :
    ∀ (count : Nat) (ctx : RuntimeCtx .quantum) (wires : BankWires N ctx)
      (parameter : Parameter N ctx) (cells : Readouts N ctx)
      {Reference : Register} {History : Type} [Fintype History]
      (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History)),
      BasisSeeded.Holds (seed N wires) state →
        BasisSeeded.Holds (seed N (endWires N wires count))
          ((codeFrom N ctx wires parameter cells count).execute environment Reference state) := by
  intro count
  induction count with
  | zero =>
    intro ctx wires parameter cells Reference History _ state seeded
    exact BasisSeeded.mapHistory _ state.skip
      (BasisSeeded.mapHistory _ state seeded (fun record => (record, ())))
      (fun record => (record.1.1, (record.1.2, record.2)))
  | succ count ih =>
    intro ctx wires parameter cells Reference History _ state _
    let allocation := retain N ctx
    let first := atHead N wires parameter cells
    let tail := codeFrom N (next N ctx) (liftWires N wires)
      (liftParameter N parameter) (liftCells N cells) count
    let retained := allocation.execute environment Reference state
    let rounded := first.execute environment Reference retained
    have firstSeed := round_seeded N (liftWires N wires)
      (liftParameter N parameter) (liftCells N cells)
      (RuntimeResults.head (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx)
      environment retained
    have tailSeed := ih (next N ctx) (liftWires N wires)
      (liftParameter N parameter) (liftCells N cells) rounded firstSeed
    have bodySeed := BasisSeeded.seq (environment := environment) first tail _ retained tailSeed
    exact BasisSeeded.seq (environment := environment) allocation (first.seq tail) _
      state bodySeed

/-- The actual native source and all sixteen reuse rounds preserve the original complete seed. -/
lemma code_seeded {N : Nat} (input : Input N)
    (base : RuntimeCtx .quantum) (wires : BankWires N base) (original : Readouts N base)
    (environment : RuntimeRound.Fixed.model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (RuntimeRound.Fixed.model.HiddenState × History))
    (seeded : BasisSeeded.Holds (seed N wires) state) :
    BasisSeeded.Holds (seed N (endWires N (sampledWires N base wires) 16))
      ((code N base wires original).execute environment Reference state) := by
  let source := ShorStyle.Canonical.Sampler.Retained.circuit
    (model := RuntimeRound.Fixed.model) base N
  let sampled := source.execute environment Reference state
  have sourceSeed := ShorStyle.Canonical.Sampler.Retained.samplerRetained_seeded
    (model := RuntimeRound.Fixed.model) (environment := environment)
    input.samplerInput _ state seeded
  have repeated := codeFrom_seeded N environment 16 (ProductDispatch.sampled base N)
    (sampledWires N base wires) (sampledParameter N base) (sampledCells N base original)
    sampled sourceSeed
  exact BasisSeeded.seq (environment := environment) source (rounds N base wires original) _
    state repeated

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
