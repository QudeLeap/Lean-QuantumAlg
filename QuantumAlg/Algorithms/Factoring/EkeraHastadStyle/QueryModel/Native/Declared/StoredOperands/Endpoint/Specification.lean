/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Probability

/-!
# Local admissibility and the exact success event of the borrowed EH run

Initialization requires that the supplied modulus be the original declared
value on each positive local block. Taking a reference extension leaves those
masses unchanged. This specification uses the original independent accepted
factors and batch failure law.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The actual borrowed modulus is correct in every positive block of the
local joint caller and service state. -/
def admitsModulus
    (state : ExecutionState (Store (borrowedContext base N) × (model N).HiddenState)
      (borrowedContext base N).register) : Prop :=
  ∀ entry, 0 < (state.block entry).mass → (entry.1.read (borrowedModulus base N)).toNat = N

/-- Local admission holds on every external reference extension, store by store. -/
lemma admitsModulus_of_local {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : admitsModulus base N original.localState) :
    ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N := by
  intro entry active
  apply admitted entry
  simpa only [OracleInput.oracleInput_localState_block, DensityOperator.marginalLeft_mass]
    using active

/-- The actual initial-store/result relation has exactly the original success
mass for each admitted input and each requested number of batches. -/
lemma borrowedRun_success (input : Input N) (count : Nat) {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → admitsModulus base N original.localState) :
    ((borrowedRun base noQuantum N count).relationalDistribution (sourceEnvironment input)
      original).toOuterMeasure {pair | pair.2 ∈ Retry.Finite.AllKeys.accepts N} =
        1 - Retry.Finite.AllKeys.sourceFailure input ^ count := by
  let actual := borrowedRun base noQuantum N count
  have projection :
      (actual.relationalDistribution (sourceEnvironment input)
        original).toOuterMeasure {pair | pair.2 ∈ Retry.Finite.AllKeys.accepts N} =
      (actual.outputDistribution (sourceEnvironment input)
        original).toOuterMeasure (Retry.Finite.AllKeys.accepts N) := by
    simp only [AlgorithmRun.relationalDistribution, AlgorithmRun.outputDistribution,
      PMF.toOuterMeasure_map_apply]
    rfl
  exact projection.trans ((congrArg
    (fun distribution : PMF (LatticeBatchRecoveryOutput.OutputShape N).Value =>
      distribution.toOuterMeasure (Retry.Finite.AllKeys.accepts N))
    (borrowedRun_sourceDistribution base noQuantum N input count original
      (fun nonzero => admitsModulus_of_local base N original (admitted nonzero)))).trans
    (Retry.Finite.AllKeys.sourceDistribution_success input count))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
