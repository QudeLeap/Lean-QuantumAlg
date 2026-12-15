/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Observation
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word

/-! # Correct fitted solutions in the actual small-order output distribution. -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation
open Execution
noncomputable section

lemma canonicalRun_small_output_supported
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : Input.Witness width scalarWidth)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    {Reference : Register}
    (supplied : OracleInput services
      (Input.Context.pre .quantum width scalarWidth) Reference)
    (validInput : ∀ entry, 0 < (supplied.state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
    ∀ value ∈ (run.outputDistribution environment supplied).support,
      ∃ scalar < witness.instanceData.subgroupOrder,
        (CShape.wordOfNat (scalarWidth + 4) scalar).toNat = scalar ∧
        scalar • witness.instanceData.basePoint.toMathlib =
          witness.instanceData.targetPoint.toMathlib ∧
        value = .optionSome (CShape.wordOfNat (scalarWidth + 4) scalar) := by
  let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
  dsimp only
  intro value supported
  change value ∈ ((run.executionDistribution environment supplied).map run.result).support
    at supported
  obtain ⟨record, recordSupported, same⟩ :=
    (PMF.mem_support_map_iff run.result (run.executionDistribution environment supplied) value).mp
      supported
  have positive : 0 < ((run.execute environment Reference supplied.state).block record).mass :=
    (ExecutionState.mem_support_toPMF_iff
      (run.execute environment Reference supplied.state)
      (run.execute_normalized environment supplied) record).mp recordSupported
  obtain ⟨scalar, bounded, fitted, solution, returned, _flag, _preserved⟩ :=
    canonicalRun_small_record_correct width scalarWidth services witness environment
      Reference supplied.state validInput small record positive
  exact ⟨scalar, bounded, fitted, solution, same.symm.trans returned⟩

lemma canonicalRun_small_output_probability_one
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : Input.Witness width scalarWidth)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    {Reference : Register}
    (supplied : OracleInput services
      (Input.Context.pre .quantum width scalarWidth) Reference)
    (validInput : ∀ entry, 0 < (supplied.state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
    (run.outputDistribution environment supplied).toOuterMeasure
      {value | ∃ scalar < witness.instanceData.subgroupOrder,
        (CShape.wordOfNat (scalarWidth + 4) scalar).toNat = scalar ∧
        scalar • witness.instanceData.basePoint.toMathlib =
          witness.instanceData.targetPoint.toMathlib ∧
        value = .optionSome (CShape.wordOfNat (scalarWidth + 4) scalar)} = 1 := by
  let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
  dsimp only
  apply (PMF.toOuterMeasure_apply_eq_one_iff
    (run.outputDistribution environment supplied) _).mpr
  intro value supported
  exact canonicalRun_small_output_supported width scalarWidth services witness environment
    supplied validInput small value supported

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation
