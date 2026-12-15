/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.PositiveReference.Prefix
import all QuantumAlg.Core.Execution.Borrowed.First

/-! # The actual same-bank tail starts at the result of the real first prefix -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets
  firstCompleted nextCompleted

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma firstAdvance_tail_reference {tail : CShape}
    (borrowed : FirstBorrowedRead tail modulus) (laterCount : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Factor N → ℂ) (left right : Reference.Index) :
    let advanced := (firstCompleted base noQuantum N modulus).execute (sourceEnvironment input)
      Reference state
    let tailCode := Circuit.forRange laterCount (fun _ => nextCompleted base noQuantum N modulus)
    ExecutionState.referenceFiberSum (tailCode.execute (sourceEnvironment input) Reference advanced)
      (fun entry _ => weight (resultRead base noQuantum N entry.1)) left right =
    ExecutionState.referenceFiberSum advanced
      (fun entry _ => Optional.Distribution.moment (firstSuccessDistribution N input)
        laterCount (selectedRead base noQuantum N entry.1) weight) left right := by
  let first := firstCompleted base noQuantum N modulus
  let advanced := first.execute (sourceEnvironment input) Reference state
  have advancedNormalized : advanced.IsNormalized :=
    (first.execute_mass (sourceEnvironment input) Reference state).trans normalized
  have advancedAdmitted := firstAdvance_admitted base noQuantum N modulus input borrowed state
    admitted
  have aligned := firstAdvance_aligned base noQuantum N modulus input state normalized admitted
  exact storedLater_factor_reference base noQuantum N modulus borrowed input laterCount
    advanced advancedNormalized advancedAdmitted aligned weight left right

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
