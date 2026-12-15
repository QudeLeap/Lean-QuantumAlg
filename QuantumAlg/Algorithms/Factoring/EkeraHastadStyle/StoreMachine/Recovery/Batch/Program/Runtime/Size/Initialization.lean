/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Depth
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed

/-! # Static count for actual native initialization and complete pair reset -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

noncomputable section

open Execution ClassicalRoutines

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N sourceWidth : Nat}

/-- All five fixed native operations precede the original modular-power body. -/
lemma runtimeSetup_size (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeCandidateModularSetup.Refs ctx N) :
    (LatticeCandidateModularSetup.runtimeSetupInto (model := model) modulus refs).size =
      Modular.NativePower.Runtime.Borrowed.codeSize (modulusBits N) + 10 := by
  have prepared :
      (LatticeCandidateModularSetup.runtimePrepareInto (model := model) modulus refs).size =
        9 := rfl
  rw [LatticeCandidateModularSetup.runtimeSetupInto, Circuit.circuit_seq_size,
    prepared, Modular.NativePower.Runtime.Borrowed.into_size]
  omega

/-- The actual initializer writes the three reused quadratic constants. -/
private lemma runtimeQuadraticInitialization_size
    (source : CInputRef ctx (.unsignedWord (modulusBits N + 1)))
    (cells : QuadraticScratchLayout.Cells ctx N) :
    (QuadraticScratchInitialization.into (model := model) source cells).size = 7 :=
  rfl

private lemma pairResetList_size (refs : LatticePairFactorRecovery.Refs ctx N)
    (destinations : List LatticePairRecoveryReset.Cell) :
    (LatticePairRecoveryReset.clearCells (model := model) refs destinations).size =
      2 * destinations.length + 1 := by
  induction destinations with
  | nil => rfl
  | cons head tail prior =>
      simp only [LatticePairRecoveryReset.clearCells, Circuit.circuit_seq_size,
        BitWord.instruction, Circuit.circuit_classical_size, List.length_cons, prior]
      omega

/-- The ordered original thirteen physical writes, with their final identity. -/
lemma runtimePairReset_size (refs : LatticePairFactorRecovery.Refs ctx N) :
    (LatticePairRecoveryReset.into (model := model) refs).size = 27 := by
  rw [LatticePairRecoveryReset.into, pairResetList_size]
  rfl

/-- The upper-bound loader stores one shift body, irrespective of its repetition count. -/
lemma runtimeCandidateConstants_size {width : Nat} (m : Nat)
    (refs : LatticeCandidateConstants.Refs ctx width) :
    (LatticeCandidateConstants.loadInto (model := model) m refs).size = 8 := rfl

/-- The actual shared setup is present even when the pair fold is empty. -/
lemma runtimeSharedInitialization_size (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeSharedQuadraticInitialization.Refs ctx N) :
    (LatticeSharedQuadraticInitialization.runtimeInto (model := model) modulus refs).size =
      Modular.NativePower.Runtime.Borrowed.codeSize (modulusBits N) + 18 := by
  rw [LatticeSharedQuadraticInitialization.runtimeInto, Circuit.circuit_seq_size,
    runtimeSetup_size, runtimeQuadraticInitialization_size]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
