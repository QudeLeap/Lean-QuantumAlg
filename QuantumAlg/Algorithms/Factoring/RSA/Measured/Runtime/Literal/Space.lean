/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed.Run
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Axes
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Round
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Scratch

/-! # Literal independent resident and auxiliary axes of the actual borrowed RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ShortDLP.CompiledMAU.Recycling
open RSA2048.Measured.Runtime

noncomputable section

private def literalRecoveryScratchBits (N : Nat) : Nat :=
  LatticeBatchRecoveryWorkspace.allocationBits N + (8 * modulusBits N + 2)

private lemma recoveryScratch_projection (N : Nat) :
    RecoveryScratch N .classicalBits = literalRecoveryScratchBits N := by
  change
    (LatticeBatchRecoveryWorkspace.allocationSpace (kind := .quantum) N +
      ClassicalRoutines.Modular.NativePower.powerSpace .quantum
        (modulusBits N) : SpacePool .quantum) .classicalBits = _
  rw [LatticeBatchRecoveryWorkspace.batchAllocationSpace_eq_bits]
  rfl

private def literalScratchBits (N : Nat) : Nat :=
  scalarScratch (modulusBits N) (arithmeticBits N)
    (roundScratchBits (arithmeticBits N) (signedWidth (arithmeticBits N)))
    (literalRecoveryScratchBits N)

private lemma scratch_projection (N : Nat) :
    runtimeScratchSpace N .classicalBits = literalScratchBits N := by
  rw [scalarScratch_projection, recoveryScratch_projection, literalScratchBits]
  exact congrArg (fun round => scalarScratch (modulusBits N) (arithmeticBits N)
    round (literalRecoveryScratchBits N)) (roundScratch_classicalBits _)

variable [Configuration]

private def literalLiveBits (N count : Nat) : Nat :=
  count * (19 * modulusBits N + membersPerBatch * measurementBits N + 2) + modulusBits N + 1 +
    (4 * arithmeticBits N + 1) +
      (resultBits (shortLogBits N) (tradeoffBits N) + (arithmeticBits N - 2))

private lemma live_classical_projection (N count : Nat) :
    runtimeLiveSpace N count .classicalBits = literalLiveBits N count := by
  let classical := fun (pool : SpacePool .quantum) => pool .classicalBits
  have frame : classical (RSA.Recycling.ClassicalFrame.frameSpace N count) =
      RSA.Recycling.ClassicalFrame.classicalBits N count :=
    congrArg classical (RSA.Recycling.ClassicalFrame.rsaRecyclingFrame_frameSpace_eq N count)
  change classical (RSA.Recycling.ClassicalFrame.frameSpace N count) +
    (4 * arithmeticBits N + 1) + 0 +
    ((resultBits (shortLogBits N) (tradeoffBits N) + (arithmeticBits N - 2)) *
      CShape.bitWidth (.finite 2)) = _
  rw [frame]
  simp only [literalLiveBits, RSA.Recycling.ClassicalFrame.classicalBits, Nat.add_zero,
    show CShape.bitWidth (.finite 2) = 1 by decide, Nat.mul_one]

private lemma live_quantum_projection (N count : Nat) (dimension : ℕ+) :
    runtimeLiveSpace N count (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then 2 * arithmeticBits N + 4 else 0 := by
  rw [runtimeLiveSpace, runtimeFrameSpace,
    RSA.Recycling.ClassicalFrame.rsaRecyclingFrame_frameSpace_eq]
  simp only [operandSpace, SpacePool.ofShape, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  change (MAU.Multiplication.Gidney.Measured.Physical.qubits
    (arithmeticBits N)).toQuantumLayout.dimensionCount dimension = _
  rw [QubitLayout.toQuantumLayout_dimensionCount,
    MAU.Multiplication.Gidney.Measured.Physical.encoding_width]

/-- Zero batches retain one optional output; positive batches retain the one real bank. -/
def literalAddedBits (N count : Nat) : Nat :=
  if count = 0 then modulusBits N + 1 else literalLiveBits N count + literalScratchBits N

private def literalQubits (N count : Nat) : Nat :=
  if count = 0 then 0 else 2 * arithmeticBits N + 4

private lemma added_classical_projection (N count : Nat) :
    runtimeSpaceLimit N count .classicalBits = literalAddedBits N count := by
  cases count with
  | zero => rfl
  | succ later =>
      simp only [runtimeSpaceLimit, Pi.add_apply, literalAddedBits,
        ite_eq_right (Nat.succ_ne_zero later), live_classical_projection, scratch_projection]

private lemma added_quantum_projection (N count : Nat) (dimension : ℕ+) :
    runtimeSpaceLimit N count (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then literalQubits N count else 0 := by
  cases count with
  | zero =>
      simp only [runtimeSpaceLimit, NativeRetryEmpty.additionalSpace_quantum,
        literalQubits]
      simp
  | succ later =>
      simp only [runtimeSpaceLimit, Pi.add_apply, runtimeScratch_quantum, Nat.add_zero,
        live_quantum_projection, literalQubits, ite_eq_right (Nat.succ_ne_zero later)]

omit [Configuration] in
private lemma literal_quantum_axis (bits qubits : Nat) (dimension : ℕ+) :
    SpacePool.ofCounts [(.classicalBits, bits), (.quantumSystems 2, qubits)]
      (.quantumSystems dimension) = if (2 : ℕ+) = dimension then qubits else 0 := by
  by_cases dimensionTwo : (2 : ℕ+) = dimension
  · subst dimension
    simp [SpacePool.ofCounts]
  · have distinct : (SpaceAxis.quantumSystems (2 : ℕ+) : SpaceAxis .quantum) ≠
        SpaceAxis.quantumSystems dimension := by
      intro same
      exact dimensionTwo (SpaceAxis.quantumSystems.inj same)
    simp [SpacePool.ofCounts, dimensionTwo, distinct]

omit [Configuration] in
private lemma space_eq_of_axes (pool : SpacePool .quantum) (bits qubits : Nat)
    (classical : pool .classicalBits = bits)
    (quantum : ∀ dimension, pool (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then qubits else 0) :
    pool = SpacePool.ofCounts [(.classicalBits, bits), (.quantumSystems 2, qubits)] := by
  funext axis
  cases axis with
  | classicalBits => exact classical
  | quantumSystems dimension =>
      exact (quantum dimension).trans (literal_quantum_axis bits qubits dimension).symm

/-- Native scratch and retained outputs do not charge the input word as auxiliary. -/
lemma canonical_auxiliary_lit (N count : Nat) :
    (borrowedContext (.empty : RuntimeCtx .quantum) N).auxiliarySpace +
      runtimeSpaceLimit N count =
      SpacePool.ofCounts
        [(.classicalBits, literalAddedBits N count),
          (.quantumSystems 2, literalQubits N count)] := by
  rw [borrowedContext, RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty,
    zero_add]
  funext axis
  cases axis with
  | classicalBits => exact added_classical_projection N count
  | quantumSystems dimension =>
      exact (added_quantum_projection N count dimension).trans
        (literal_quantum_axis (literalAddedBits N count) (literalQubits N count) dimension).symm

/-- The modulus word is the only incoming resident coordinate in the canonical caller. -/
lemma canonical_resident_lit (N count : Nat) :
    (borrowedContext (.empty : RuntimeCtx .quantum) N).residentSpace + runtimeSpaceLimit N count =
      SpacePool.ofCounts
        [(.classicalBits, arithmeticBits N + 1 + literalAddedBits N count),
          (.quantumSystems 2, literalQubits N count)] := by
  rw [borrowedContext, RuntimeCtx.residentSpace_addBorrowedInput, RuntimeCtx.residentSpace_empty]
  refine space_eq_of_axes _ _ _ ?_ ?_
  · change (arithmeticBits N + 1) + 0 + runtimeSpaceLimit N count .classicalBits = _
    rw [Nat.add_zero, added_classical_projection]
  · intro dimension
    change 0 + 0 + runtimeSpaceLimit N count (.quantumSystems dimension) = _
    simp only [Nat.zero_add]
    exact added_quantum_projection N count dimension

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
