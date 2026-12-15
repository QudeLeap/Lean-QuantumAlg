/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Space.Literal
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Integer
import all QuantumAlg.Components.Classical.Oracle.FiniteGroup
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Base.Accounting.Context

/-! # Two-axis literal allowances for the actual complete borrowed-input DLP run -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private lemma ofCounts_bits_layout (encoded qubits : Nat) (pool : SpacePool .quantum)
    (classical : pool .classicalBits = 0)
    (quantum : ∀ dimension, pool (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then qubits else 0) :
    bits encoded + pool =
      SpacePool.ofCounts [(.classicalBits, encoded), (.quantumSystems 2, qubits)] := by
  funext axis
  cases axis with
  | classicalBits =>
      change encoded + pool .classicalBits = _
      rw [classical, Nat.add_zero]
      rfl
  | quantumSystems dimension =>
      change 0 + pool (.quantumSystems dimension) = _
      rw [Nat.zero_add, quantum]
      by_cases equal : (2 : ℕ+) = dimension
      · subst dimension
        simp [SpacePool.ofCounts]
      · have distinct : (SpaceAxis.quantumSystems (2 : ℕ+) : SpaceAxis .quantum) ≠
            SpaceAxis.quantumSystems dimension :=
          fun same => equal (SpaceAxis.quantumSystems.inj same)
        simp [SpacePool.ofCounts, equal, distinct]

private lemma bank_dimension (geometry : Geometry) (dimension : ℕ+) :
    SpacePool.ofQuantumLayout geometry.layout (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then 2 * geometry.phaseWidth + geometry.orderWidth else 0 := by
  have qubits : (fun wire : Fin geometry.qubitCount => (geometry.layout.wire wire).dimension) =
      fun _ => (2 : ℕ+) := funext (geometryQubit geometry)
  change geometry.layout.dimensionCount dimension = _
  unfold QuantumLayout.dimensionCount QuantumLayout.dimensions
  rw [qubits, List.ofFn_const]
  by_cases equal : (2 : ℕ+) = dimension
  · subst dimension
    rw [List.count_replicate_self, ite_eq_left rfl, Geometry.qubitCount, Nat.two_mul]
  · simp [List.count_replicate, equal]

private lemma finite_two_space : (SpacePool.ofShape (.finite 2) : SpacePool .quantum) = bits 1 :=
  (shape_bits _).trans (congrArg bits (by decide))

private lemma retained_allocation_bits (width count : Nat) :
    (SpacePool.ofShape (.option (.unsignedWord width)) +
      (SpacePool.ofShape (.finite 2) + count • SpacePool.ofShape (.finite 2)) :
        SpacePool .quantum) = bits (count + width + 2) := by
  rw [shape_bits (.option (.unsignedWord width)), CShape.bitWidth_option,
    CShape.bitWidth_unsignedWord, finite_two_space]
  have scaled : count • bits 1 = bits count := by
    apply SpacePool.ext
    intro axis
    rw [Pi.smul_apply]
    cases axis with
    | classicalBits =>
      change count • (1 : Nat) = count
      rw [Nat.nsmul_eq_mul, Nat.mul_one]
    | quantumSystems _ =>
      change count • (0 : Nat) = 0
      exact nsmul_zero count
  rw [scaled, bits_add 1 count, bits_add (1 + width) (1 + count)]
  apply congrArg bits
  omega

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma borrowed_input_bits :
    (inputContext geometry G).residentSpace =
      bits (geometry.orderWidth + 1 + 2 * Nat.clog 2 (Fintype.card G)) := by
  rw [inputContext, RuntimeCtx.residentSpace_addBorrowedInput,
    generatorContext, RuntimeCtx.residentSpace_addBorrowedInput,
    orderContext, RuntimeCtx.residentSpace_addBorrowedInput, RuntimeCtx.residentSpace_empty,
    add_zero, word_space, shape_bits (.finite (ClassicalFiniteGroupOracle.cardinality G))]
  change bits (Nat.clog 2 (Fintype.card G)) +
    (bits (Nat.clog 2 (Fintype.card G)) + bits (geometry.orderWidth + 1)) = _
  rw [bits_add, bits_add]
  congr 1
  omega

private lemma borrowed_input_auxiliary :
    (inputContext geometry G).auxiliarySpace = 0 := by
  simp only [inputContext, generatorContext, orderContext,
    RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty]

private lemma result_resident_allocation :
    (resultContext geometry G).residentSpace =
      bits (retryCapacity geometry.orderWidth * (geometry.phaseWidth + geometry.phaseWidth) +
        geometry.phaseWidth + 2) +
        (SpacePool.ofQuantumLayout geometry.layout +
          bits (geometry.orderWidth + 1 + 2 * Nat.clog 2 (Fintype.card G))) := by
  simp only [resultContext, resultShapes, RetainedCells.context_residentSpace,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    readoutContext, RuntimeCtx.residentSpace_addRetained, MeasurementCells.context_residentSpace,
    bankContext, RuntimeCtx.residentSpace_addOwnedLayout, borrowed_input_bits]
  rw [← retained_allocation_bits]
  ac_rfl

private lemma result_auxiliary_allocation :
    (resultContext geometry G).auxiliarySpace =
      bits (retryCapacity geometry.orderWidth * (geometry.phaseWidth + geometry.phaseWidth) +
        geometry.phaseWidth + 2) + SpacePool.ofQuantumLayout geometry.layout := by
  simp only [resultContext, resultShapes, RetainedCells.context_auxiliarySpace,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    readoutContext, RuntimeCtx.auxiliarySpace_addRetained,
    MeasurementCells.context_auxiliarySpace, bankContext, RuntimeCtx.auxiliarySpace_addOwnedLayout,
    borrowed_input_auxiliary]
  rw [← retained_allocation_bits]
  ac_rfl

private abbrev literalScratchBits (n t : Nat) : Nat :=
  let capacity := 4608 * (n + 1)
  let countBits := Nat.size capacity
  let powerBits := (2 * t + n + 3) * capacity + 2
  (10 * powerBits + 2 * countBits + n + 4) +
    Nat.max (t + 1) (Nat.max (2 * ((n + 1) * (n + 1) + 8 * (n + 1) + 5)) (36 * t + 51))

private abbrev literalRetainedBits (n t : Nat) : Nat :=
  (4608 * (n + 1)) * (t + t) + t + 2

private abbrev literalAuxiliaryBits (n t : Nat) : Nat :=
  literalScratchBits n t + literalRetainedBits n t

private abbrev literalBorrowedBits (n cardinality : Nat) : Nat :=
  n + 1 + 2 * Nat.clog 2 cardinality

private lemma group_resident_space (scratch retained borrowed : Nat) (bank : SpacePool .quantum) :
    bits scratch + (bits retained + (bank + bits borrowed)) =
      bits (scratch + retained + borrowed) + bank := by
  rw [← bits_add (scratch + retained) borrowed, ← bits_add scratch retained]
  ac_rfl

/-- Literal auxiliary reserve counts the owned bank and actual classical allocation. -/
lemma auxiliaryBudget_eq_literal :
    auxiliaryBudget geometry G =
      SpacePool.ofCounts
        [(.classicalBits, literalAuxiliaryBits geometry.orderWidth geometry.phaseWidth),
          (.quantumSystems 2, 2 * geometry.phaseWidth + geometry.orderWidth)] := by
  rw [auxiliaryBudget, runtimeScratchSpace_literal, result_auxiliary_allocation]
  change bits (literalScratchBits geometry.orderWidth geometry.phaseWidth) +
    (bits (literalRetainedBits geometry.orderWidth geometry.phaseWidth) +
      SpacePool.ofQuantumLayout geometry.layout) = _
  rw [← add_assoc, bits_add]
  exact ofCounts_bits_layout _ _ _ rfl (bank_dimension geometry)

/-- Literal resident reserve adds the order and both actual borrowed group encodings. -/
lemma residentBudget_eq_literal :
    residentBudget geometry G =
      SpacePool.ofCounts
        [(.classicalBits, literalAuxiliaryBits geometry.orderWidth geometry.phaseWidth +
          literalBorrowedBits geometry.orderWidth (Fintype.card G)),
          (.quantumSystems 2, 2 * geometry.phaseWidth + geometry.orderWidth)] := by
  rw [residentBudget, runtimeScratchSpace_literal, result_resident_allocation]
  change bits (literalScratchBits geometry.orderWidth geometry.phaseWidth) +
    (bits (literalRetainedBits geometry.orderWidth geometry.phaseWidth) +
      (SpacePool.ofQuantumLayout geometry.layout +
        bits (literalBorrowedBits geometry.orderWidth (Fintype.card G)))) = _
  rw [group_resident_space]
  exact ofCounts_bits_layout _ _ _ rfl (bank_dimension geometry)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
