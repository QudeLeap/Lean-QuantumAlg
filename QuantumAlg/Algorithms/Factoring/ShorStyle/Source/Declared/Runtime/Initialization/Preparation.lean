/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Sampling.Preparation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Layout.Zero
import all QuantumAlg.Core.Execution.Preparation.Seed
import all QuantumAlg.Core.Execution.Prepared.LayoutAgreement

/-! # The actual zero preparation seeds the original Shor bank -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
variable {environment : (executionModel N).Environment}

/-- The actual initial allocation and zero preparation establish the declared
member's zero basis in every complete input-store and reference block. -/
lemma sampling_prepare_seeded {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((executionModel N).HiddenState × History)) :
    BasisSeeded.Holds (bankContext base noQuantum N).quantumLayout.zeroLabel
      ((Sampling.prepare base noQuantum N).execute environment Reference state) := by
  have empty : base.systemCount = 0 := by
    change base.quantumWires.length = 0
    rw [noQuantum]
    rfl
  have sameWires : (layout N).wires =
      (bankContext base noQuantum N).quantumLayout.wires :=
    ((bankContext base noQuantum N).quantumLayout_wires.trans
      (bankContext_wires base noQuantum N)).symm
  have matched := preparedEmptyBasisEquiv_eq_basisOfEqualWires
    base base.canonicalFreshKey (layout N)
    base.canonicalFreshKey_fresh (allocationDisjoint base noQuantum N)
    empty sameWires (BasisPreparation.zero (layout N)).value
  have sourceZero : (BasisPreparation.zero (layout N)).value =
      (QuantumSignature.qubitsIndexEquiv (bankQubits N)).symm 0 := by
    funext index
    apply Fin.ext
    change 0 = (finTwoEquiv.symm
      ((0 : Fin (2 ^ bankQubits N)).val.testBit
        index.rev.val)).val
    simp only [Fin.val_zero, Nat.zero_testBit]
    rfl
  have mapped :
      (Execution.basisOfEqualWires (layout N)
        (bankContext base noQuantum N).quantumLayout sameWires)
          (BasisPreparation.zero (layout N)).value =
        (bankContext base noQuantum N).quantumLayout.zeroLabel := by
    rw [sourceZero]
    exact basis_zero N
      (bankContext_wires base noQuantum N)
  have seed : preparedEmptyBasisEquiv base base.canonicalFreshKey (layout N)
      base.canonicalFreshKey_fresh (allocationDisjoint base noQuantum N)
      empty (BasisPreparation.zero (layout N)).value =
        (bankContext base noQuantum N).quantumLayout.zeroLabel :=
    matched.trans mapped
  have actual := Circuit.prepareZero_empty_seeded (environment := environment)
    (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model (modulusBits N) (phaseBits N))
    (operations := BitWord.model)
    (services := ClassicalOracleModel.empty)
    base.canonicalFreshKey (layout N)
    base.canonicalFreshKey_fresh (allocationDisjoint base noQuantum N)
    empty state
  simpa +instances only [Sampling.prepare, bankContext, seed] using actual

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
