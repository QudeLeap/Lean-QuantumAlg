/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Initialization
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Output
import all QuantumAlg.Util.Real.Geometric

/-!
# The actual capacity program meets the declared success target

The single stored modulus travels from the caller through initialization and
each fresh round, including actual verification and first-success selection.
The public target determines the actual number of attempts.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution ClassicalRoutines CapacityLoop

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The exact public count has the geometric success floor on the actual caller input. -/
lemma output_success_ge_power (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N)) (positive : 0 < extra + modulusBits N)
    (modulus : CInputRef base (.unsignedWord (extra + modulusBits N + 1)))
    (count : Nat) {Reference : Register}
    (original : OracleInput (CapacityQuery.model (extra + modulusBits N)).classicalOracles
      base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    1 - failureRatio (extra + modulusBits N) ^ count ≤
      ((runAtCount base noQuantum (extra + modulusBits N) positive modulus
        count).outputDistribution (CapacityQuery.environment bounds) original).toOuterMeasure
      {value | AcceptedFactor declared value} := by
  cases count with
  | zero => simp
  | succ further =>
    let width := extra + modulusBits N
    let environment := CapacityQuery.environment bounds
    let count := further + 1
    let init := ready base noQuantum width
    let placed := liftInput base noQuantum width modulus
    let references := refs base noQuantum width
    let wires := bankWires base noQuantum width
    let frame := ready_frame base noQuantum width modulus
    let loop := CapacityLoop.code placed references wires count
    let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
    let started := init.execute environment Reference entered
    have enteredNorm := original.state.mapClassical_normalized original.normalized
      (fun entry => (entry.1, (entry.2, entry.1)))
    have startedNorm := (init.execute_mass environment Reference entered).trans enteredNorm
    have stored (entry) (positive : 0 < (entered.block entry).mass) :
        (entry.1.read modulus).toNat = N := by
      obtain ⟨incoming, same, present⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
        original.state (fun value => (value.1, (value.2, value.1))) entry).1 positive
      rw [← congrArg Prod.fst same]
      exact legal incoming present
    have initial := ready_admitted base noQuantum declared modulus environment entered stored
    have actual := code_success_ge_power declared bounds count (bank base noQuantum width) placed
      references wires frame started startedNorm initial
    let passed := loop.execute environment Reference started
    let passedNorm := (loop.execute_mass environment Reference started).trans startedNorm
    let read (store : Store (post base noQuantum width count)) :=
      store.read (FirstAccepted.cellRead (CapacityLoop.finalFeedback count references).result)
    have readout :
        (runAtCount base noQuantum width positive modulus count).outputDistribution
          environment original = (passed.toPMF passedNorm).map (fun entry => read entry.1) := by
      unfold AlgorithmRun.outputDistribution AlgorithmRun.executionDistribution
      let combined := Circuit.seq init loop
      let after := combined.execute environment Reference entered
      have sequence := Circuit.execute_seq (environment := environment) init loop entered
      exact mapped_readout passed after _ sequence passedNorm
        ((combined.execute_mass environment Reference entered).trans enteredNorm)
        (fun entry => read entry.1)
    rw [readout]
    exact actual

private lemma calibrated_failure_le (width : Nat) (positive : 0 < width)
    {target : Real} (targetPositive : 0 < target) :
    failureRatio width ^ CapacityCalibration.shorCount width target ≤ ENNReal.ofReal target := by
  have strict := CapacityCalibration.shor_failure_between_zero_one positive
  have reciprocal : (0 : Real) ≤ 1 / (48 * (width : Real)) := by positivity
  rw [failureRatio, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ reciprocal,
    ← ENNReal.ofReal_pow strict.1.le]
  exact ENNReal.ofReal_le_ofReal
    (RealLog.pow_natCeil_logRatio_le strict.1 strict.2 targetPositive)

/-- The actual endpoint meets every positive target at the supplied padding width. -/
private lemma output_success_ge_at_extra (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = [])
    {N extra : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N)) (positive : 0 < extra + modulusBits N)
    (modulus : CInputRef base (.unsignedWord (extra + modulusBits N + 1)))
    (target : Real) (targetPositive : 0 < target) {Reference : Register}
    (original : OracleInput (CapacityQuery.model (extra + modulusBits N)).classicalOracles
      base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    ENNReal.ofReal (1 - target) ≤
      ((run base noQuantum (extra + modulusBits N) positive modulus
        target).outputDistribution (CapacityQuery.environment bounds) original).toOuterMeasure
      {value | AcceptedFactor declared value} := by
  let count := CapacityCalibration.shorCount (extra + modulusBits N) target
  rw [ENNReal.ofReal_sub _ targetPositive.le, ENNReal.ofReal_one]
  exact (tsub_le_tsub_left (calibrated_failure_le _ positive targetPositive) 1).trans
    (output_success_ge_power base noQuantum declared bounds positive modulus count original legal)

/-- The same runtime circuit attains the declared success target at any adequate capacity. -/
lemma output_success_ge (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N width) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1)))
    (target : Real) (targetPositive : 0 < target) {Reference : Register}
    (original : OracleInput (CapacityQuery.model width).classicalOracles base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    ENNReal.ofReal (1 - target) ≤
      ((run base noQuantum width positive modulus target).outputDistribution
        (CapacityQuery.environment bounds) original).toOuterMeasure
          {value | AcceptedFactor declared value} := by
  have capacity : modulusBits N ≤ width :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).2 bounds.register_fits
  obtain ⟨extra, exactWidth⟩ := Nat.exists_eq_add_of_le capacity
  have padded : width = extra + modulusBits N := exactWidth.trans (Nat.add_comm _ _)
  clear exactWidth
  subst width
  exact output_success_ge_at_extra base noQuantum declared bounds positive modulus target
    targetPositive original legal

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
