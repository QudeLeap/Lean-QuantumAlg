/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Output
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Calibration
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Success

/-! # Same-execution success of the rational run on a borrowed stored modulus -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityLoop

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual rational run has the selected branch’s geometric success floor. -/
private lemma output_success_ge_power_at_extra (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N (extra + modulusBits N))
    (positive : 0 < extra + modulusBits N)
    (modulus : CInputRef base (.unsignedWord (extra + modulusBits N + 1)))
    (count : Nat) {Reference : Register}
    (original : OracleInput (CapacityQuery.model (extra + modulusBits N)).classicalOracles
      base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    1 - parityFailure N (extra + modulusBits N) ^ count ≤
      ((runAtCount base noQuantum (extra + modulusBits N) positive modulus
        count).outputDistribution (CapacityQuery.environment bounds) original).toOuterMeasure
      {value | AcceptedFactor declared value} := by
  cases count with
  | zero => simp
  | succ further =>
    let width := extra + modulusBits N
    let environment := CapacityQuery.environment bounds
    let count := further + 1
    let init := CapacityMachine.ready base noQuantum width
    let placed := CapacityMachine.liftInput base noQuantum width modulus
    let references := CapacityMachine.refs base noQuantum width
    let wires := CapacityMachine.bankWires base noQuantum width
    let frame := CapacityMachine.ready_frame base noQuantum width modulus
    let loop := parityCode placed references wires count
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
    have initial := CapacityMachine.ready_admitted base noQuantum declared modulus environment
      entered stored
    have actual := parityCode_success_ge_power declared bounds count (CapacityMachine.bank base
      noQuantum width) placed
      references wires frame started startedNorm initial
    let passed := loop.execute environment Reference started
    let passedNorm := (loop.execute_mass environment Reference started).trans startedNorm
    let read (store : Store (CapacityMachine.post base noQuantum width count)) :=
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

private lemma output_success_ge_power (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    {Reference : Register}
    (original : OracleInput (CapacityQuery.model width).classicalOracles base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    1 - parityFailure N width ^ count ≤
      ((runAtCount base noQuantum width positive modulus count).outputDistribution
        (CapacityQuery.environment bounds) original).toOuterMeasure
      {value | AcceptedFactor declared value} := by
  have capacity : modulusBits N ≤ width :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).2 bounds.register_fits
  obtain ⟨extra, exactWidth⟩ := Nat.exists_eq_add_of_le capacity
  have padded : width = extra + modulusBits N := exactWidth.trans (Nat.add_comm _ _)
  clear exactWidth
  subst width
  exact output_success_ge_power_at_extra base noQuantum declared bounds positive modulus count
    original legal

/-- The original positive rational schedule meets its unmodified failure target. -/
lemma rational_output_success (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1)))
    (target : Real) (targetPositive : 0 < target) {Reference : Register}
    (original : OracleInput (CapacityQuery.model width).classicalOracles base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let count := max 1 (CapacityCalibration.shorCount width target)
    ENNReal.ofReal (1 - target) ≤
      ((runAtCount base noQuantum width positive modulus count).outputDistribution
        (CapacityQuery.environment bounds) original).toOuterMeasure
      {value | AcceptedFactor declared value} := by
  let count := max 1 (CapacityCalibration.shorCount width target)
  have counted : CapacityCalibration.shorCount width (effectiveTarget width target) = count :=
    effectiveTarget_count positive targetPositive
  have loss := CapacityMachine.calibrated_failure_le width positive
    (effectiveTarget_pos positive targetPositive)
  rw [counted] at loss
  have parity : parityFailure N width ≤ failureRatio width := by
    by_cases even : Even N
    · rw [parityFailure, ite_eq_left even]
      exact bot_le
    · rw [parityFailure, ite_eq_right even]
  have realTarget := ENNReal.ofReal_le_ofReal (effectiveTarget_le width target)
  have actualLoss := (pow_le_pow_left' parity count).trans (loss.trans realTarget)
  rw [ENNReal.ofReal_sub _ targetPositive.le, ENNReal.ofReal_one]
  exact (tsub_le_tsub_left actualLoss 1).trans
    (output_success_ge_power base noQuantum declared bounds positive modulus count original legal)

end

end QuantumAlg.Factoring.ShorStyle.Rational
