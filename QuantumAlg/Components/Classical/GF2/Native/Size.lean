/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native
import all QuantumAlg.Components.Classical.GF2.Native.Echelon.Size
import all QuantumAlg.Components.Classical.GF2.Native.Candidate.Size
import all QuantumAlg.Components.Classical.GF2.Native.Decision.Size
import all QuantumAlg.Components.Classical.GF2.Native.Validation.Size

/-!
# Independent static size of the complete GF(2) reducer

The formula charges all initializers and three fixed success controls,
including every stored untaken body. It depends only on the public row and
word dimensions, independently of input bits and runtime branch records.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

noncomputable section

/-- A dimension-only upper bound for the complete same-context recovery syntax. -/
public def intoCodeSize (rowCount width : Nat) : Nat :=
  4 * rowCount * rowCount * width + 64 * rowCount * width +
    21 * rowCount + 14 * width + 62

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- Every original stage and both arms of each success test fit the independent bound. -/
lemma into_size_le (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (used : CWriteRef ctx (.unsignedWord rowCount))
    (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
    (columns candidate zero : CWriteRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (into (model := model) input matrix used rows columns candidate zero success output).size ≤
      intoCodeSize rowCount width := by
  have prefixBound := loadAndReduce_size_le (model := model) input matrix used rows columns
  simp only [into, whenSuccessful, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    Circuit.circuit_id_size, selectUniqueFree_size, buildCandidate_size,
    checkCandidateNonzero_size, validateSamples_size]
  change 1 + (loadAndReduce (model := model) input matrix used rows columns).size +
    (1 + 1 + (1 + 1 + (1 + 21 +
      (1 + (1 + (width * (20 * rowCount + 2) + 3) + 1) +
        (1 + (1 + 9 + 1) + (1 + (1 + (rowCount * (4 * width + 14) + 3) + 1) + 1)))))) ≤ _
  unfold intoCodeSize
  nlinarith only [prefixBound]

end

end QuantumAlg.ClassicalRoutines.GF2.Native
