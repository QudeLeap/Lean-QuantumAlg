/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.LLL
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.NearestPlane.SavedTarget
import all QuantumAlg.Components.Classical.TerminalDecode.Size

/-! # Static size of the original pair decoding, basis load and saved-target reduction -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines
open ClassicalAlgorithms.TerminalDecode

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N width : Nat}

private lemma terminal_size (refs : BatchMachine.Refs ctx N) :
    (BatchMachine.decodeInto (model := model) refs).size = 6 * measurementBits N + 10 := by
  have unpacked : (BatchMachine.fullDecodeInto (model := model) refs).size =
      6 * measurementBits N + 1 := by
    rw [BatchMachine.fullDecodeInto, TerminalDecode.intoFromBitRefs,
      TerminalDecode.foldBitRefs_size,
      List.length_ofFn]
  have split : (BatchMachine.copySplitInto (model := model) refs).size = 8 := rfl
  rw [BatchMachine.decodeInto, Circuit.circuit_seq_size, unpacked, split]
  omega

private lemma pairDecode_size (refs : BatchMachine.PairRefs ctx N) :
    (BatchMachine.decodePairInto (model := model) refs).size = 12 * measurementBits N + 21 := by
  rw [BatchMachine.decodePairInto, Circuit.circuit_seq_size, terminal_size, terminal_size]
  omega

private lemma basis_size (m ell : Nat) (refs : BatchMachine.PairRefs ctx N)
    (output : LatticeLoading.RawOutputRefs ctx width) :
    (LatticeBasis.loadBasisInto (model := model) (m := m) (ell := ell) refs output).size = 24 :=
  rfl

private lemma centeredTarget_size (refs : LatticeTarget.Refs ctx width) :
    (LatticeTarget.centeredTargetInto (model := model) refs).size = 17 := by
  have prepared : (LatticeTarget.prepareInto (model := model) refs).size = 9 := rfl
  simp only [LatticeTarget.centeredTargetInto, Circuit.circuit_seq_size, prepared,
    LatticeTarget.finishInto, LatticeTarget.halfInto, LatticeTarget.negateInto,
    Circuit.circuit_ifBit_size, BitWord.instruction, Circuit.circuit_classical_size]

private lemma target_size (m ell : Nat) (refs : LatticeWideTargetMachine.Refs ctx m ell width) :
    (LatticeWideTargetMachine.loadTargetInto (model := model) refs).size = 45 := by
  have scaled : (LatticeWideTargetMachine.preimagesInto (model := model) refs).size = 9 := rfl
  simp only [LatticeWideTargetMachine.loadTargetInto, Circuit.circuit_seq_size, scaled,
    LatticeTargetPoint.loadTargetPointInto, centeredTarget_size]

private lemma decodeTarget_size (refs : LatticeWideLllMachine.Refs ctx N) :
    (LatticeWideLllMachine.decodeTargetInto (model := model) refs).size =
      12 * measurementBits N + 92 := by
  have decoded :
      (LatticeWideInitializationPrefix.decodeBasisInto (model := model)
        (LatticeWideLllMachine.prefixRefs refs)).size = 12 * measurementBits N + 46 := by
    rw [LatticeWideInitializationPrefix.decodeBasisInto, Circuit.circuit_seq_size,
      pairDecode_size, basis_size]
    omega
  rw [LatticeWideLllMachine.decodeTargetInto, Circuit.circuit_seq_size, decoded, target_size]
  omega

private lemma sourceLll_size (refs : LatticeWideLllMachine.Refs ctx N) :
    (LatticeWideLllMachine.pairToLllInto (model := model) refs).size =
      12 * measurementBits N + 579 := by
  rw [LatticeWideLllMachine.pairToLllInto, Circuit.circuit_seq_size, decodeTarget_size,
    initializedLll_size]
  omega

/-- Count the actual saved target and complete nearest-plane program after source reduction. -/
lemma savedTarget_size (refs : LatticePairNearestPlaneSavedTarget.Refs ctx N) :
    (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto
      (model := model) refs).size = 12 * measurementBits N + 863 := by
  have copied : (LatticePairNearestPlaneSavedTarget.copyInto (model := model) refs).size = 5 := rfl
  simp only [LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto,
    Circuit.circuit_seq_size, sourceLll_size, LatticePairNearestPlaneSavedTarget.copyNearestInto,
    copied, threeInto_size]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
