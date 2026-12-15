/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Size
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Physical
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.BankReset
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Context
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Size
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Program
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Lattice.Fold

/-! # Static size of the actual original RSA member selector and restarted member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured

open Execution MAU.Multiplication.Gidney.Measured

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (m ell width : Nat)

/-- All literal source-load gates and the actual complete placement are counted. -/
lemma load_size_le (N : Nat) :
    (load base noQuantum m ell width N).size ≤ 2 * (2 * width + 4) + 2 := by
  rw [load, unitaryOfEqualWires_size, sourceLoad]
  have bounded := EncodedBit.Word.BasisLoad.program_size_le
    (Physical.qubits width) .empty (seedLabel width N)
  have physicalWidth := Physical.encoding_width width
  omega

/-- The sole initial bank allocation, all retained result cells and source load fit this limit. -/
def prepareSizeLimit (m ell width : Nat) : Nat :=
  2 * (ShortDLP.CompiledMAU.Recycling.resultBits m ell + (width - 2)) + 2 * (2 * width + 4) + 7

lemma prepare_size_le (N : Nat) :
    (prepare base noQuantum m ell width N).size ≤ prepareSizeLimit m ell width := by
  have loaded := load_size_le base noQuantum m ell width N
  have syntaxSize : (prepare base noQuantum m ell width N).size =
      1 + 1 + (1 + (MeasurementCells.allocate (model := model) (bankContext base noQuantum width)
        2 (resultBits m ell + (width - 2))).size +
        (1 + (load base noQuantum m ell width N).size)) :=
    rfl
  rw [syntaxSize, MeasurementCells.allocate_size]
  unfold prepareSizeLimit
  omega

private lemma bankReset_size_le :
    (BankReset.code base noQuantum m ell width).size ≤ 9 * (2 * width + 4) + 5 := by
  let qubits := BankReset.measuredBankReset_allQubits base noQuantum m ell width
  have size : (BankReset.code base noQuantum m ell width).size ≤
      9 * (context base noQuantum m ell width).systemCount + 5 :=
    ZReset.BankParallel.run_size_le (oracles := .empty) (operations := BitWord.model)
      (services := .empty) qubits
  exact size.trans_eq (congrArg (fun count => 9 * count + 5)
    (systemCount_eq base noQuantum m ell width))

/-- Each complete bank reset and fresh source load is retained in the measured member. -/
lemma resetReload_size_le (N : Nat) :
    (Reload.resetReload base noQuantum m ell width N).size ≤ 11 * (2 * width + 4) + 9 := by
  have reset := bankReset_size_le base noQuantum m ell width
  have loaded := load_size_le base noQuantum m ell width N
  rw [Reload.resetReload, Circuit.circuit_seq_size, Reload.code, Circuit.circuit_unitary_size]
  omega

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model)
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

private def armLimit (N : Nat) : Nat :=
  Finset.univ.sup fun word : Fin (2 ^ modulusBits N) =>
    let raw := ProductDispatch.withFirst N word
    1 + memberSizeLimit (shortLogBits N) (tradeoffBits N) (modulusWord N)
      (parameterGenerator N raw) (parameterTargetWord N raw)

private def selectedLimit (N : Nat) : Nat :=
  2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) + 2 ^ modulusBits N * armLimit N

/-- Every stored arm, paid packed result and full native restart is charged. -/
def codeSizeLimit (N : Nat) : Nat :=
  selectedLimit N + 11 * (2 * arithmeticBits N + 4) + 12

variable [Configuration] (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N count : Nat)

private lemma arm_size_le (input : Input N) (word : Fin (2 ^ modulusBits N)) :
    (arm base noQuantum N count input word).size ≤ armLimit N := by
  let raw := ProductDispatch.withFirst N word
  let limit := 1 + memberSizeLimit (shortLogBits N) (tradeoffBits N) (modulusWord N)
    (parameterGenerator N raw) (parameterTargetWord N raw)
  have physical : (arm base noQuantum N count input word).size ≤ limit := by
    unfold arm foldMeasured
    rw [Circuit.circuit_embed_size]
    exact Nat.add_le_add_left
      (member_size_le (frame base N count) (frameNoQuantum base noQuantum N count)
        (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
        (measuredRSA_arithmeticBits_atLeastTwo input) (modulusWord N)
        (parameterGenerator N raw) (parameterTargetWord N raw)) 1
  let budget : Fin (2 ^ modulusBits N) → Nat := fun index =>
    let entry := ProductDispatch.withFirst N index
    1 + memberSizeLimit (shortLogBits N) (tradeoffBits N) (modulusWord N)
      (parameterGenerator N entry) (parameterTargetWord N entry)
  have maximum : budget word ≤ Finset.univ.sup budget :=
    Finset.le_sup (f := budget) (Finset.mem_univ word)
  change limit ≤ armLimit N at maximum
  exact physical.trans maximum

private lemma selected_size_le (input : Input N) (batch : Fin count) :
    (selected base noQuantum N count input batch).size ≤ selectedLimit N := by
  let parameter := storedParameter base noQuantum N count batch
  let arms := arm base noQuantum N count input
  change (Circuit.ProductFieldCases.code (width := modulusBits N) parameter arms).size ≤
    2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) + 2 ^ modulusBits N * armLimit N
  exact Circuit.ProductFieldCases.code_size_le parameter arms (armLimit N)
    (arm_size_le base noQuantum N count input)

/-- Attach the independent canonical bound to the same original physical measured member. -/
lemma code_size_le (input : Input N) (batch : Fin count) (index : Fin membersPerBatch) :
    (code base noQuantum N count input batch index).size ≤ codeSizeLimit N := by
  have selection := selected_size_le base noQuantum N count input batch
  have packed : (pack base noQuantum N count batch index).size = 1 := rfl
  have restarted : (reset base noQuantum N count).size ≤
      11 * (2 * arithmeticBits N + 4) + 9 :=
    resetReload_size_le (frame base N count) (frameNoQuantum base noQuantum N count)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat
  rw [code, Circuit.circuit_seq_size, Circuit.circuit_seq_size, packed]
  unfold codeSizeLimit
  omega

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
