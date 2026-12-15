/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.PositiveReference
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Structure
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Readout
import all QuantumAlg.Core.Execution.Borrowed.First

/-! # Joint state of the actual positive retry code with installed borrowed input -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets
  firstCompleted nextCompleted

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma completedPositive_joint_entry {tail : CShape}
    (borrowed : FirstBorrowedRead tail modulus) (laterCount : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (value : Factor N) :
    let actual := completedPositiveRun base noQuantum N modulus laterCount
    let seed := (Retry.context base noQuantum N).quantumLayout.zeroLabel
    JointEntryLaw actual (sourceEnvironment input) state seed value
      (Retry.Finite.AllKeys.sourceDistribution input (laterCount + 1) value).toReal := by
  let actual := completedPositiveRun base noQuantum N modulus laterCount
  let entered := actual.code.execute (sourceEnvironment input) Reference state
  let seed := (Retry.context base noQuantum N).quantumLayout.zeroLabel
  let distribution := Retry.Finite.AllKeys.sourceDistribution input (laterCount + 1)
  have seeded := completedPositive_seeded (environment := sourceEnvironment input)
    base noQuantum N modulus laterCount state
  have weights := storedPositive_reference base noQuantum N modulus input borrowed laterCount
    state normalized admitted
  exact fun left right leftRef rightRef =>
    BasisSeeded.readout_entry_of_reference
      (source := base) (ctx := Retry.context base noQuantum N) (Reference := Reference)
      (SourceHistory := (model N).HiddenState × History)
      (History := (model N).HiddenState × (History × actual.code.Path))
      state entered seed seeded actual.output.eval distribution weights value left right leftRef
      rightRef

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
