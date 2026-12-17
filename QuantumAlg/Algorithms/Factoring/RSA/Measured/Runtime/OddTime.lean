/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.QuantumTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Support
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Batch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Chain

/-! # Complete supported duration of the original stored-modulus RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

/-- The real preparation costs at most one quantum layer and every batch costs its members. -/
def runOddQuantumTimeBound (N count : Nat) : Nat :=
  1 + count * membersOddQuantumTimeBound N

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (specification : Input N) (environment : Model.Environment) {Reference : Register}

private lemma positive_time (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    SupportedTime (positiveCode base noQuantum N modulus specification later) environment
      state (runOddQuantumTimeBound N (later + 1)) := by
  let count := later + 1
  let opening := firstMemberPrefix base noQuantum N modulus later
  let first := membersAndRecover base noQuantum N modulus specification count 0
  let body := fun index : Fin later =>
    nextBatch base noQuantum N modulus specification count index.succ
  let remaining := Circuit.forRange later body
  let choose := select base noQuantum N count
  let prepared := opening.execute environment Reference state
  let firstDone := first.execute environment Reference prepared
  obtain ⟨firstTime, firstReady⟩ :=
    positive_first_ready base noQuantum N modulus specification environment largeWidth odd
      later state admitted
  have remainingTime := later_batches_time base noQuantum N modulus specification environment
    largeWidth odd later firstDone firstReady
  let assembled := opening.seq (first.seq (remaining.seq choose))
  have same : positiveCode base noQuantum N modulus specification later = assembled := rfl
  have bounded : SupportedTime assembled environment state (runOddQuantumTimeBound N count) :=
    SupportedTime.four environment opening first remaining choose state
      (membersOddQuantumTimeBound N) (later * membersOddQuantumTimeBound N)
      (runOddQuantumTimeBound N count) (opening_time base noQuantum N modulus later)
      firstTime remainingTime (fun path => (select_quantumTime_zero base noQuantum N count path).le)
      (positive_time_formula later (membersOddQuantumTimeBound N))
  exact same.symm ▸ bounded

/-- The public resource projection is taken on positive paths of the same complete run. -/
lemma positive_supported_odd_time (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    (state : ExecutionState (Store base × Model.HiddenState) (base.register.prod Reference))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (path : (positiveRun base noQuantum N modulus specification later).code.Path)
    (supported : (positiveRun base noQuantum N modulus specification later).Supports
      environment Reference state path) :
    (positiveRun base noQuantum N modulus specification later).code.quantumTime path ≤
      runOddQuantumTimeBound N (later + 1) := by
  classical
  let code := positiveCode base noQuantum N modulus specification later
  let remember := fun entry : Store base × Model.HiddenState => (entry.1, (entry.2, entry.1))
  let initial := state.mapClassical remember
  change 0 < (((code.execute environment Reference initial).mapClassical
    (fun row => row.2.2.2)).block path).mass at supported
  obtain ⟨result, samePath, massPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ path).mp supported
  have legal : ∀ entry, 0 < (initial.block entry).mass → (entry.1.read modulus).toNat = N := by
    intro entry active
    obtain ⟨original, same, positive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state remember entry).mp active
    rw [← congrArg Prod.fst same]
    exact admitted original positive
  rw [← samePath]
  exact positive_time base noQuantum N modulus specification environment largeWidth odd later
    initial legal result massPositive

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
