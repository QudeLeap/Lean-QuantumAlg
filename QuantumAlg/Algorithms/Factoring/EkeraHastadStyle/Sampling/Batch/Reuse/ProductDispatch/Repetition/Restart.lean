/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.Seed
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.ParameterLayout
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Resources
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Resources
import Lean.Elab.Tactic.Omega

/-! # Physical measurement and unconditional seed of a positive literal repetition -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

private lemma round_measured (N : Nat) {ctx : RuntimeCtx .quantum}
    (wires : BankWires N ctx) (parameter : Parameter N ctx)
    (cells : Readouts N ctx) (destination : Packed N ctx)
    (path : (round N wires parameter cells destination).Path) :
    Resource.Event.measurement (model := RuntimeRound.Fixed.model) (2 : ℕ+) ∈
      (round N wires parameter cells destination).eventTrace path := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  have systems := RuntimeRound.Fixed.shortDLP_runtimeRound_systemCount m ell width wires
  have nonempty : 0 < ctx.systemCount := by
    rw [systems, totalQubits_eq]
    have real : 0 < shortLogBits N := by
      unfold shortLogBits
      omega
    change 0 < shortLogBits N + 2 * tradeoffBits N + 2 * arithmeticBits N
    omega
  unfold round RuntimeRound.Fixed.resetReload at path ⊢
  have bank := ZReset.BankParallel.code_measured (oracles := .empty)
    (operations := BitWord.model) (services := .empty)
    (RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width wires) nonempty path.2.2.2.1
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
    (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl bank)))))))

/-- Every positive run retains an actual measurement in the first round's original path. -/
lemma codeFrom_measured (N : Nat) (ctx : RuntimeCtx .quantum) (wires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx) (count : Nat)
    (path : (codeFrom N ctx wires parameter cells (count + 1)).Path) :
    Resource.Event.measurement (model := RuntimeRound.Fixed.model) (2 : ℕ+) ∈
      (codeFrom N ctx wires parameter cells (count + 1)).eventTrace path := by
  let allocation := retain N ctx
  let first := atHead N wires parameter cells
  let tail := codeFrom N (next N ctx) (liftWires N wires)
    (liftParameter N parameter) (liftCells N cells) count
  let actual : (allocation.seq (first.seq tail)).Path := path
  have head : Resource.Event.measurement (model := RuntimeRound.Fixed.model) (2 : ℕ+) ∈
      first.eventTrace actual.2.1 :=
    round_measured N (liftWires N wires) (liftParameter N parameter) (liftCells N cells)
      (RuntimeResults.head (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx) actual.2.1
  change _ ∈ (allocation.seq (first.seq tail)).eventTrace actual
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl head)))

/-- The first measured reset establishes the fixed seed from any complete incoming state. -/
lemma codeFrom_positive_seeded (N : Nat) (environment : RuntimeRound.Fixed.model.Environment)
    (ctx : RuntimeCtx .quantum) (wires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx) (count : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History)) :
    BasisSeeded.Holds (seed N (endWires N wires (count + 1)))
      ((codeFrom N ctx wires parameter cells (count + 1)).execute environment Reference state) := by
  let allocation := retain N ctx
  let first := atHead N wires parameter cells
  let tail := codeFrom N (next N ctx) (liftWires N wires)
    (liftParameter N parameter) (liftCells N cells) count
  let retained := allocation.execute environment Reference state
  let rounded := first.execute environment Reference retained
  have firstSeed := round_seeded N (liftWires N wires) (liftParameter N parameter)
    (liftCells N cells) (RuntimeResults.head (shortLogBits N) (tradeoffBits N)
      (arithmeticBits N) ctx) environment retained
  have tailSeed := codeFrom_seeded N environment count (next N ctx) (liftWires N wires)
    (liftParameter N parameter) (liftCells N cells) rounded firstSeed
  have complete := BasisSeeded.seq (environment := environment) first tail _ retained tailSeed
  exact BasisSeeded.seq (environment := environment) allocation (first.seq tail) _ state complete

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
