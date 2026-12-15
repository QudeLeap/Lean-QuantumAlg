/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Size
public import QuantumAlg.Primitives.FTQC.Toffoli7T.Base
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Primitives.FTQC.Toffoli7T.Base
import all QuantumAlg.Primitives.FTQC.CliffordLayers
import all QuantumAlg.Analysis.FTQC.CliffordT.Word
import all QuantumAlg.Analysis.FTQC.CliffordT.Identities
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Parallel

/-!
# Stored syntax of the strict seven-T Toffoli

Every literal gate, idle word, parallel node and block-sequence node is
counted. The complete word has 87 nodes before its owned-layout placement
and enclosing execution node, giving the stated total of 89.
-/

namespace QuantumAlg.FTQC

noncomputable section

open CliffordT UnitaryCircuit

private lemma word_size (oracles : OracleModel) (word : List Letter) :
    (ofWord oracles word).size = 2 * word.length + 1 := by
  induction word with
  | nil => rfl
  | cons first rest ih =>
      rw [ofWord, unitaryCircuit_seq_size, ih]
      have leaf : (first.circuit oracles).size = 1 := by cases first <;> rfl
      rw [leaf, List.length_cons]
      omega

private lemma layer3_size (oracles : OracleModel) (first second third : List Letter) :
    (layer3 oracles first second third).size =
      5 + 2 * (first.length + second.length + third.length) := by
  simp only [layer3, layer2, parallelBinary, unitaryCircuit_parallel_size,
    unitaryCircuit_relabel_size, word_size]
  omega

private lemma blocks_size {oracles : OracleModel} {n : Nat}
    (words : List (CliffordCircuit oracles n)) :
    (blocks words).size = 1 + (words.map UnitaryCircuit.size).sum + words.length := by
  rw [blocks, unitaryCircuit_sequenceList_size, unitaryCircuit_identity_size]

private lemma cx_size (oracles : OracleModel) {n : Nat} (first second : Fin n)
    (different : first ≠ second) : (cx oracles first second different).size = 1 := rfl

/-- The actual strict-model circuit stores all 87 syntax nodes of its full construction. -/
public lemma toffoli7TCircuit_size (oracles : OracleModel) :
    (toffoli7TCircuit oracles).size = 87 := by
  simp only [toffoli7TCircuit, parity7T, blocks_size, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, layer3_size, cx_size,
    tDaggerWord]
  norm_num

end

namespace Toffoli7T

/-- Static allowance for the complete strict Clifford+T execution. -/
public def codeSizeLimit : Nat := 89

/-- Count the native construction and the actual owned execution wrapper. -/
public lemma algorithm_codeSize :
    (UnitaryExecution.Owned.algorithm (toffoli7TCircuit .empty)).run.code.size = codeSizeLimit := by
  rw [UnitaryExecution.Owned.algorithm_codeSize, toffoli7TCircuit_size]
  rfl

end Toffoli7T

end QuantumAlg.FTQC
