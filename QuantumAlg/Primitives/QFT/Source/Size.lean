/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QFT.Source
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Primitives.QFT.Source
import all QuantumAlg.Primitives.QFT.Source.Reverse
import all QuantumAlg.Primitives.QFT.Source.Primitive
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-!
# Exact complete syntax of the original Fourier source

The real controlled-phase prefix, recursive tail embedding and parallel
reversal all contribute their stored nodes. The independent polynomial is
derived from those actual recurrences, including empty identities.
-/

namespace QuantumAlg.QuantumFourierTransform.Source

noncomputable section

private lemma phasePrefix_size (oracles : OracleModel) (n count : Nat) (bounded : count ≤ n) :
    (phasePrefix oracles n count bounded).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [phasePrefix, UnitaryCircuit.unitaryCircuit_seq_size, ih]
      change 1 + (2 * count + 1) + 1 = 2 * (count + 1) + 1
      omega

private lemma noSwap_size (oracles : OracleModel) (n : Nat) :
    (noSwap oracles n).size = n * n + 4 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [noSwap, UnitaryCircuit.unitaryCircuit_seq_size,
        UnitaryCircuit.unitaryCircuit_seq_size, phaseLayer, phasePrefix_size,
        tailLayer, UnitaryCircuit.unitaryCircuit_placeAt_size, ih]
      change 1 + 1 + (1 + (2 * n + 1) + (1 + (n * n + 4 * n + 1))) =
        (n + 1) * (n + 1) + 4 * (n + 1) + 1
      ring

private lemma reverse_word_size (oracles : OracleModel) (n count : Nat)
    (bounded : count ≤ n / 2) :
    (ReverseLayout.word oracles n count bounded).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [ReverseLayout.word, UnitaryCircuit.unitaryCircuit_parallel_size, ih]
      change 1 + (2 * count + 1) + 1 = 2 * (count + 1) + 1
      omega

/-- Independent dimension-only allowance for the whole original source construction. -/
public def codeSize (n : Nat) : Nat := n * n + 4 * n + 2 * (n / 2) + 4

/-- Every actual source identity, leaf, sequence, parallel arm and embedding is counted. -/
public lemma circuit_size (oracles : OracleModel) (n : Nat) :
    (circuit oracles n).size = codeSize n := by
  rw [circuit, UnitaryCircuit.unitaryCircuit_seq_size, noSwap_size, bitReverse,
    reversePrefix, UnitaryCircuit.unitaryCircuit_embed_size, reverse_word_size]
  unfold codeSize
  omega

end

end QuantumAlg.QuantumFourierTransform.Source
