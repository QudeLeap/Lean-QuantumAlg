/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space
import all QuantumAlg.Core.Base.Layout.Qubit.Quantum

/-! # Physical quantum and classical space coordinates of the fixed RSA-2048 run -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open RSA.Measured.Runtime
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

private lemma roundScratch_quantum (width : Nat) (dimension : ℕ+) :
    Member.Trial.roundScratch width (.quantumSystems dimension) = 0 := by
  let axis : SpaceAxis .quantum := .quantumSystems dimension
  let project := fun (pool : SpacePool .quantum) => pool axis
  have bankPrivate : Inputs.privateSpace width axis = 0 :=
    (congrArg project (Inputs.privateSpace_eq width)).trans rfl
  have producer :=
    MAU.Multiplication.Gidney.Measured.Runtime.Prepared.producerSpace_eq_bits (width := width)
  have producerScratch : Inputs.scratchSpace width axis = 0 :=
    (congrArg project ((Inputs.scratchSpace_eq width).trans producer)).trans rfl
  have stageScratch : Stage.extraSpace width axis = 0 := rfl
  change max (Inputs.privateSpace width axis +
    max (Inputs.scratchSpace width axis) (Stage.extraSpace width axis))
    (max ((2 * width + 4) * 0) 0) = 0
  simp only [bankPrivate, producerScratch, stageScratch, Nat.add_zero, Nat.mul_zero, Nat.max_self]

private lemma recoveryScratch_quantum (N : Nat) (dimension : ℕ+) :
    RecoveryScratch N (.quantumSystems dimension) = 0 := by
  change
    (LatticeBatchRecoveryWorkspace.allocationSpace (kind := .quantum) N +
      ClassicalRoutines.Modular.NativePower.powerSpace .quantum (modulusBits N) :
        SpacePool .quantum) (.quantumSystems dimension) = 0
  simp [LatticeBatchRecoveryWorkspace.batchAllocationSpace_eq_bits,
    ClassicalRoutines.Modular.NativePower.powerSpace, SpacePool.ofShape]

private lemma runtimeScratch_quantum (N : Nat) (dimension : ℕ+) :
    runtimeScratchSpace N (.quantumSystems dimension) = 0 := by
  have source : SourceScratch N (.quantumSystems dimension) = 0 := rfl
  have setup : SetupScratch N (.quantumSystems dimension) = 0 := rfl
  have select : SelectScratch N (.quantumSystems dimension) = 0 := rfl
  change SpacePool.count (.quantumSystems dimension) (runtimeScratchSpace N) = 0
  rw [runtimeScratchSpace]
  simp only [SpacePool.count_max]
  change max (SourceScratch N (.quantumSystems dimension))
    (max (SetupScratch N (.quantumSystems dimension))
      (max (RoundScratch N (.quantumSystems dimension))
        (max (RecoveryScratch N (.quantumSystems dimension))
          (SelectScratch N (.quantumSystems dimension))))) = 0
  have round : RoundScratch N (.quantumSystems dimension) = 0 :=
    roundScratch_quantum (arithmeticBits N) dimension
  have recovery : RecoveryScratch N (.quantumSystems dimension) = 0 :=
    recoveryScratch_quantum N dimension
  simp only [source, setup, round, recovery, select, Nat.max_self]

private lemma runtimeLive_quantum (N : Nat) (dimension : ℕ+) :
    runtimeLiveSpace N 4 (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then 2 * arithmeticBits N + 4 else 0 := by
  rw [runtimeLiveSpace, runtimeFrameSpace,
    RSA.Recycling.ClassicalFrame.rsaRecyclingFrame_frameSpace_eq]
  simp only [operandSpace, SpacePool.ofShape, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  change (MAU.Multiplication.Gidney.Measured.Physical.qubits
    (arithmeticBits N)).toQuantumLayout.dimensionCount dimension = _
  rw [QubitLayout.toQuantumLayout_dimensionCount,
    MAU.Multiplication.Gidney.Measured.Physical.encoding_width]

/-- The full native lexical peak is classical apart from the 4,100 actual two-level wires. -/
lemma runtimeSpaceLimit_eq_literal {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    runtimeSpaceLimit N 4 = SpacePool.ofCounts
      [(.classicalBits, 1_053_148_166_786), (.quantumSystems 2, 4_100)] := by
  funext axis
  cases axis with
  | classicalBits =>
      exact runtimeSpaceLimit_classicalBits model
  | quantumSystems dimension =>
      change runtimeLiveSpace N 4 (.quantumSystems dimension) +
        runtimeScratchSpace N (.quantumSystems dimension) = _
      rw [runtimeScratch_quantum, Nat.add_zero, runtimeLive_quantum,
        NativeRSA2048.model_arithmeticBits_eq model]
      by_cases same : (2 : ℕ+) = dimension
      · subst dimension
        rfl
      · have distinct : (SpaceAxis.quantumSystems (2 : ℕ+)) ≠
            SpaceAxis.quantumSystems dimension := fun equal => same (by injection equal)
        simp [SpacePool.ofCounts, same, distinct]

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
