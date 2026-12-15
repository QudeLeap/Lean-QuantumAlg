/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Construction
import all QuantumAlg.Algorithms.Teleportation.Parallel.Resources.Budget
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Parallel

/-!
# Complete static size of fixed parallel measured teleportation

All stored Alice words, physical embeddings, actual measurement nodes,
both arms of every fixed comparison and every parallel subtree contribute.
The independent linear expression includes the empty protocol's stored
identities and scopes; runtime counts do not define this specification.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel

open Execution UnitaryCircuit

noncomputable section

private def alice (count : Nat) :
    Circuit model (context count) (context count) false :=
  .unitary (onContext count (aliceWord count))

private def measured (count : Nat) :
    Circuit model (context count) (context count) false :=
  Circuit.measurementSequence (readouts count)

private lemma parallelWord_size {leftWidth rightWidth : Nat}
    (left : UnitaryCircuit AlgorithmGate.model .empty
      (QuantumSignature.qubits leftWidth).canonicalPlacement.layout)
    (right : UnitaryCircuit AlgorithmGate.model .empty
      (QuantumSignature.qubits rightWidth).canonicalPlacement.layout) :
    (parallelBinary left right).size = 1 + left.size + right.size := by
  rw [parallelBinary, unitaryCircuit_parallel_size, unitaryCircuit_relabel_size]

private lemma block_alice_size : Block.aliceWord.size = 4 := rfl

private lemma aliceWord_size (count : Nat) : (aliceWord count).size = 5 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have combined := parallelWord_size (leftWidth := 3) (rightWidth := width count)
        Block.aliceWord (aliceWord count)
      calc
        (aliceWord (count + 1)).size = 1 + Block.aliceWord.size + (aliceWord count).size :=
          combined
        _ = 5 * (count + 1) + 1 := by rw [block_alice_size, ih]; omega

private lemma alice_size (count : Nat) : (alice count).size = 5 * count + 3 := by
  change 1 + (onContext count (aliceWord count)).size = _
  rw [onContext, unitaryOfEqualWires, unitaryCircuit_embed_size, aliceWord_size]
  omega

private lemma measurements_size {ctx : RuntimeCtx .quantum} (items : List (ZReadout ctx)) :
    (Circuit.measurementSequence (allowAllocation := false) (gates := AlgorithmGate.model)
      (oracles := .empty) (operations := .empty) (classicalOracles := .empty) items).size =
        2 * items.length + 1 := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
      simp only [Circuit.measurementSequence, Circuit.size, List.length_cons, ih]
      omega

private lemma measured_size (count : Nat) : (measured count).size = 4 * count + 1 := by
  rw [measured, measurements_size]
  simp only [readouts, QubitReadouts.readouts, List.length_ofFn]
  omega

/-- Every node of the actual stored protocol is counted, including all inactive branches. -/
lemma code_size (count : Nat) : (code count).size = Resources.staticBudget count := by
  change 1 + (alice count).size +
    (1 + (measured count).size + (Feedback.code count .empty .empty .empty).size) = _
  rw [alice_size, measured_size, Feedback.code_size]
  unfold Resources.staticBudget
  omega

end

end QuantumAlg.QuantumTeleportation.Parallel
