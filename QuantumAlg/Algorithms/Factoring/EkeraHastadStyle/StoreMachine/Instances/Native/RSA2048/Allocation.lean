/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Space

/-! # Fixed RSA-2048 recovery capacity shared by the physical implementations -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRSA2048

open Execution ClassicalRoutines.NumberTheory

noncomputable section

-- Use the already proved coordinate width without reducing its operand envelope.
attribute [local irreducible] RSA.ShortLogWidths.coordinateWidth

private lemma pair_arithmetic (width modulus measured jWidth kWidth : Nat)
    (combined : measured = jWidth + kWidth) :
    104 * width + 5 * modulus + 4 * measured + 2 * jWidth + 2 * kWidth + 33 =
      104 * width + 5 * modulus + 6 * measured + 33 := by omega

private lemma pair_allocation (N : Nat) :
    LatticePairRecoveryWorkspace.allocationBits N =
      104 * LatticeWideLllMachine.Width N + 5 * Canonical.modulusBits N +
        6 * measurementBits N + 33 :=
  pair_arithmetic (LatticeWideLllMachine.Width N) (Canonical.modulusBits N)
    (measurementBits N) (BatchMachine.JWidth N) (BatchMachine.KWidth N)
    (BatchMachine.measurementBits_eq_jkWidth N)

private lemma model_pairAllocation_eq {N : Nat} (model : FixedWidthModel N) :
    LatticePairRecoveryWorkspace.allocationBits N = 782_338_382_083 := by
  conv_lhs =>
    rw [pair_allocation]
    unfold LatticeWideLllMachine.Width
    rw [model_coordinateWidth_eq model, model_modulusBits_eq model,
      model_measurementBits_eq model]
  norm_num [modulusBits, primeBits]

private lemma model_quadraticAllocation_eq {N : Nat} (model : FixedWidthModel N) :
    QuadraticScratchLayout.allocationBits N = 255_764_463_735 := by
  have coordinate : LatticePairCandidateRecovery.Width N = 7_522_484_226 :=
    model_coordinateWidth_eq model
  let scalar (width : Nat) :=
    5 * QuadraticPrefix.discriminantWidth width +
      7 * QuadraticCandidateCheck.CandidateWidth width + QuadraticPrefix.centerWidth width +
      8 * NatSqrt.workWidth (QuadraticPrefix.discriminantWidth width) + 10
  have transport : QuadraticScratchLayout.allocationBits N = scalar 7_522_484_226 :=
    congrArg scalar coordinate
  have numeric : scalar 7_522_484_226 = 255_764_463_735 := by
    norm_num [scalar, QuadraticPrefix.discriminantWidth, QuadraticPrefix.centerWidth,
      QuadraticCandidateCheck.CandidateWidth, NatSqrt.workWidth]
  exact transport.trans numeric

private lemma model_factorWidth_eq {N : Nat} (model : FixedWidthModel N) :
    LatticeBatchRecoveryWorkspaceLayout.FactorWidth N = 7_522_484_228 := by
  have coordinate : LatticePairCandidateRecovery.Width N = 7_522_484_226 :=
    model_coordinateWidth_eq model
  exact (congrArg (fun width => width + 1 + 1) coordinate).trans (by norm_num)

lemma model_recoveryAllocationBits_eq {N : Nat} (model : FixedWidthModel N) :
    LatticeBatchRecoveryWorkspace.allocationBits N = 1_053_147_816_325 := by
  conv_lhs =>
    rw [LatticeBatchRecoveryWorkspace.allocationBits, model_factorWidth_eq model,
      model_modulusBits_eq model, model_pairAllocation_eq model,
      model_quadraticAllocation_eq model]
  norm_num [modulusBits, primeBits]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRSA2048
