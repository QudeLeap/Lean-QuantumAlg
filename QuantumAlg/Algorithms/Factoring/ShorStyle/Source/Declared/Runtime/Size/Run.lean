/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Size.Round
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.LegacyScan
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Finite
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine

/-! # Independent syntax allowances for the actual original Shor initialization and runs -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

open Execution

noncomputable section

private lemma ready_size (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N : Nat) : (Initialized.ready base noQuantum N).size = 13 := rfl

private lemma body_size_le (ctx : RuntimeCtx .quantum) (N : Nat) (input : Input N)
    (sameWires : ctx.quantumWires = (layout N).wires) (count : Nat)
    (cells : LegacyScan.Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (Finite.body ctx N input sameWires cells result count).size ≤
      1 + count * (declaredRoundSize N + 1) := by
  induction count generalizing ctx with
  | zero =>
      change 1 ≤ 1 + 0 * (declaredRoundSize N + 1)
      simpa only [Nat.zero_mul, Nat.add_zero] using (le_rfl : (1 : Nat) ≤ 1)
  | succ count induction =>
      let next := Iteration.context ctx N
      let wires := (Iteration.quantumWires ctx N).trans sameWires
      let nextCells := Completion.cells ctx N cells
      let nextResult := Completion.liftWrite ctx N result
      have first := Completion.code_size_le ctx N input sameWires cells result
      have rest := induction next wires nextCells nextResult
      change 1 + (Completion.code ctx N input sameWires cells result).size +
        (Finite.body next N input wires nextCells nextResult count).size ≤
          1 + count.succ * (declaredRoundSize N + 1)
      rw [Nat.succ_mul]
      omega

private lemma pack_size (ctx : RuntimeCtx .quantum) (N count : Nat)
    (cells : LegacyScan.Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (Finite.pack ctx N count cells result).size = 1 := rfl

/-- The actual initialized first round adds the fixed retained setup syntax. -/
lemma Initialized.code_size_le (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat) (input : Input N) :
    (Initialized.code base noQuantum N input).size ≤ 14 + declaredRoundSize N := by
  have first := Completion.code_size_le (Initialized.bank base noQuantum N) N input
    (Initialized.bank_wires base noQuantum N) (Initialized.cells base noQuantum N)
    (Initialized.result base noQuantum N)
  rw [Initialized.code, Circuit.circuit_seq_size, ready_size]
  omega

/-- Independent size budget for the original finite machine and its final paid pack. -/
def declaredMachineSize (N count : Nat) : Nat := 17 + count * (declaredRoundSize N + 1)

/-- The original machine stores all requested visits and exactly one terminal pack. -/
lemma Machine.code_size_le (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat) (input : Input N) (count : Nat) :
    (Machine.code base noQuantum N input count).size ≤ declaredMachineSize N count := by
  let bank := Initialized.bank base noQuantum N
  let wires := Initialized.bank_wires base noQuantum N
  let cells := Initialized.cells base noQuantum N
  let result := Initialized.result base noQuantum N
  have bounded := body_size_le bank N input wires count cells result
  change 1 + (Initialized.ready base noQuantum N).size +
    (1 + (Finite.body bank N input wires cells result count).size +
      (Finite.pack bank N count cells result).size) ≤ declaredMachineSize N count
  rw [ready_size, pack_size, declaredMachineSize]
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
