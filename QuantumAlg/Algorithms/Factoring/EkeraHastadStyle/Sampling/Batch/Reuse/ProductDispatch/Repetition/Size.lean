/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Size
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Resources
import all QuantumAlg.Primitives.ShortDLP.Layout
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Program
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Lattice.Fold

/-! # Independent literal size of the actual chronological Ekerå–Håstad round -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

private def canonicalArmSize (N : Nat) (word : Fin (2 ^ modulusBits N)) : Nat :=
  let raw := ProductDispatch.withFirst N word
  2 + (compiledCircuit (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N
    (parameterUnit raw) (parameterTarget raw)).size

/-- Independent ceiling over the original canonical source words and both placement nodes. -/
def armSizeLimit (N : Nat) : Nat :=
  Finset.univ.sup (canonicalArmSize N)

private lemma arm_size_le (N : Nat) {ctx : RuntimeCtx .quantum}
    (wires : BankWires N ctx) (word : Fin (2 ^ modulusBits N)) :
    (arm N wires word).size ≤ armSizeLimit N := by
  have placed : (arm N wires word).size = canonicalArmSize N word := by
    simp only [arm, canonicalArmSize, Circuit.circuit_unitary_size,
      RuntimePlacement.memberProgram, unitaryOfEqualWires_size, ← Nat.add_assoc]
  exact placed.le.trans (Finset.le_sup (Finset.mem_univ word))

/-- Include every complete stored member arm and the original full-tag selectors. -/
def dispatchSizeLimit (N : Nat) : Nat :=
  2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) + 2 ^ modulusBits N * armSizeLimit N

/-- The actual complete selected program is bounded by the independent source-arm ceiling. -/
lemma dispatch_size_le (N : Nat) {ctx : RuntimeCtx .quantum}
    (wires : BankWires N ctx) (parameter : Parameter N ctx) :
    (Circuit.ProductFieldCases.code parameter (arm N wires)).size ≤ dispatchSizeLimit N :=
  Circuit.ProductFieldCases.code_size_le parameter (arm N wires) (armSizeLimit N)
    (arm_size_le N wires)

/-- Add the exact readouts, pack, full reset, reload, and sequential nodes. -/
def roundSizeLimit (N : Nat) : Nat :=
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  dispatchSizeLimit N + 2 * measurementBits N +
    9 * ShortDLP.totalQubits (registerParameters m ell width) +
    2 * (reloadGates m ell width N).length + 14

/-- All live stages of the same literal round fit the independent static syntax budget. -/
lemma round_size_le (N : Nat) {ctx : RuntimeCtx .quantum}
    (wires : BankWires N ctx) (parameter : Parameter N ctx)
    (cells : Readouts N ctx) (destination : Packed N ctx) :
    (round N wires parameter cells destination).size ≤ roundSizeLimit N := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  have systems := RuntimeRound.Fixed.shortDLP_runtimeRound_systemCount m ell width wires
  let qubits := RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width wires
  have resetSize : (ZReset.BankParallel.code (oracles := .empty)
      qubits BitWord.model .empty).size ≤ 9 * ctx.systemCount + 5 :=
    ZReset.BankParallel.run_size_le (oracles := .empty) (operations := BitWord.model)
      (services := .empty) qubits
  have reset := resetSize.trans_eq (congrArg (fun count => 9 * count + 5) systems)
  have selected := dispatch_size_le N wires parameter
  have reload :
      (RuntimePlacement.reloadProgram m ell width wires N).size =
        2 * (reloadGates m ell width N).length + 2 := by
    rw [RuntimePlacement.reloadProgram, unitaryOfEqualWires_size,
      ShortDLP.CompiledMAU.reloadProgram, EncodedBit.GateSpec.gateSpec_programList_size]
    omega
  unfold round RuntimeRound.Fixed.resetReload
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    Circuit.circuit_seq_size, Circuit.measurementSequence_size,
    Circuit.circuit_unitary_size, reload]
  have measured : (RuntimeRound.Fixed.readouts m ell width wires cells).length =
      measurementBits N :=
    RuntimeRound.Fixed.shortDLP_runtimeReadouts_length m ell width wires cells
  have packed : (BitWord.instruction (execution := RuntimeRound.Fixed.model)
      (RuntimeRound.Fixed.packing m ell width cells destination)).size = 1 := rfl
  change _ ≤ dispatchSizeLimit N + 2 * measurementBits N +
    9 * ShortDLP.totalQubits (registerParameters m ell width) +
    2 * (reloadGates m ell width N).length + 14
  rw [measured, packed]
  omega

/-- Each round stores one retained output cell and its two sequential connectors. -/
def codeFromSizeLimit (N count : Nat) : Nat := 1 + count * (3 + roundSizeLimit N)

/-- The actual chronological syntax stores every member and every distinct retained result. -/
lemma codeFrom_size_le (N : Nat) (ctx : RuntimeCtx .quantum) (wires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx) (count : Nat) :
    (codeFrom N ctx wires parameter cells count).size ≤ codeFromSizeLimit N count := by
  induction count generalizing ctx with
  | zero =>
      have empty : (codeFrom N ctx wires parameter cells 0).size = 1 := rfl
      simpa only [empty, codeFromSizeLimit, Nat.zero_mul, Nat.add_zero] using (Nat.le_refl 1)
  | succ count ih =>
      have head : (atHead N wires parameter cells).size ≤ roundSizeLimit N :=
        round_size_le N (liftWires N wires) (liftParameter N parameter) (liftCells N cells)
          (RuntimeResults.head (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx)
      let suffix := codeFrom N (next N ctx) (liftWires N wires) (liftParameter N parameter)
        (liftCells N cells) count
      have tail : suffix.size ≤ codeFromSizeLimit N count :=
        ih (next N ctx) (liftWires N wires) (liftParameter N parameter) (liftCells N cells)
      change ((retain N ctx).seq ((atHead N wires parameter cells).seq suffix)).size ≤ _
      have kept : (retain N ctx).size = 1 := rfl
      rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, kept]
      simp only [codeFromSizeLimit, Nat.add_mul, Nat.one_mul] at tail ⊢
      omega

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
