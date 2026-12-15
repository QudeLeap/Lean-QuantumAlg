/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Padded

/-! # Compare the two actual paid banks with the original consecutive parallel source words -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

private lemma pairedOperator_inputs {left right caller : RuntimeCtx .quantum}
    {width : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1))) (store : Store caller)
    (environment : oracles.Interpretation) :
    let copies := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
    let pair := (placement.embedding.store copies).1
    let children := ContextUnion.split separate pair
    let leftFrame := ContextEmbedding.alongUnion left right separate
    let rightFrame := ContextEmbedding.alongUnionRight left right separate
    twoBankPreparationOperator (oracles := oracles) placement borrowed first.record
        (first.operator environment) (second.operator environment) store =
      placement.embedding.liftUnitary
        (rightFrame.liftUnitary (second.operator environment children.2) *
          leftFrame.liftUnitary (first.operator environment children.1)) := by
  let copies := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
  let pair := (placement.embedding.store copies).1
  let leftFrame := ContextEmbedding.alongUnion left right separate
  let rightFrame := ContextEmbedding.alongUnionRight left right separate
  let original := leftFrame.store pair
  let next := ((first.record (oracles := oracles)) original.1).1
  have rightStable : (rightFrame.store (leftFrame.store.symm (next, original.2))).1 =
      original.2 := by
    dsimp only [rightFrame]
    rw [ContextEmbedding.contextEmbedding_union_store_swap_value]
    change ((leftFrame.store (leftFrame.store.symm (next, original.2))).swap).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  have leftStable : original = ContextUnion.split separate pair := by
    unfold original leftFrame
    rw [ContextEmbedding.alongUnion_store]
    rfl
  change placement.embedding.liftUnitary
      (rightFrame.liftUnitary (second.operator environment
        (rightFrame.store (leftFrame.store.symm (next, original.2))).1) *
        leftFrame.liftUnitary (first.operator environment original.1)) = _
  rw [rightStable, leftStable]

variable {left right caller : RuntimeCtx .quantum}
    {width ambient : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (fits : width + 1 ≤ ambient)

local notation "leftJoin" => ContextEmbedding.alongUnion left right separate
local notation "rightJoin" => ContextEmbedding.alongUnionRight left right separate

/-- The original left and right Fourier register positions in the actual caller geometry. -/
structure ConsecutiveBankPorts where
  overall : Fin (ambient + ambient) ↪ Fin caller.systemCount
  firstPorts : Fin ambient ↪ Fin left.systemCount
  secondPorts : Fin ambient ↪ Fin right.systemCount
  overallDims : ∀ port, (caller.quantumLayout.wire (overall port)).dimension = 2
  firstDims : ∀ port, (left.quantumLayout.wire (firstPorts port)).dimension = 2
  secondDims : ∀ port, (right.quantumLayout.wire (secondPorts port)).dimension = 2
  originalLeft : ∀ port, placement.embedding.position ((leftJoin).position (firstPorts port)) =
    overall ((binaryPrefixEmbedding ambient ambient).position port)
  originalRight : ∀ port, placement.embedding.position ((rightJoin).position (secondPorts port)) =
    overall ((binarySuffixEmbedding ambient ambient).position port)
  firstLogical : ∀ bit : Fin (width + 1), first.position bit =
    firstPorts (WireAddress.littleEndianWire (bit.castLE fits))
  secondLogical : ∀ bit : Fin (width + 1), second.position bit =
    secondPorts (WireAddress.littleEndianWire (bit.castLE fits))

private lemma pairedSource_ports
    (word : UnitaryCircuit AlgorithmGate.model oracles (binaryLayout ambient))
    (environment : oracles.Interpretation) (layout : ConsecutiveBankPorts placement fits) :
    placement.embedding.liftUnitary
        ((rightJoin).liftUnitary
          (operatorAt (binaryLayout ambient) right.quantumLayout layout.secondPorts
            (fun i => (layout.secondDims i).symm) (word.matrix environment)) *
          (leftJoin).liftUnitary
            (operatorAt (binaryLayout ambient) left.quantumLayout layout.firstPorts
              (fun i => (layout.firstDims i).symm) (word.matrix environment))) =
      operatorAt (binaryLayout (ambient + ambient)) caller.quantumLayout layout.overall
        (fun i => (layout.overallDims i).symm)
        ((ConcreteCircuitAccess.pairConsecutiveCircuit word).matrix environment) := by
  simp only [ContextEmbedding.liftUnitary_eq_operatorAt]
  unfold ConcreteCircuitAccess.pairConsecutiveCircuit
  rw [parallel_matrix_raw]
  have leftMatrix :
      (binaryPrefixEmbedding ambient ambient).liftOperator (word.matrix environment) =
        operatorAt (binaryLayout ambient) (binaryLayout (ambient + ambient))
          (binaryPrefixEmbedding ambient ambient).position (fun _ => rfl)
          (word.matrix environment) :=
    operatorAt_of_embedding _ _ _ _ _
  have rightMatrix :
      (binarySuffixEmbedding ambient ambient).liftOperator
          ((word.relabel (binarySuffixShift ambient)).matrix environment) =
        operatorAt (binaryLayout ambient) (binaryLayout (ambient + ambient))
          (binarySuffixEmbedding ambient ambient).position (fun _ => rfl)
          (word.matrix environment) := by
    rw [relabel_matrix]
    exact operatorAt_of_relabel _ _ _ _ _ _
  rw [leftMatrix, rightMatrix, operatorAt_mul, operatorAt_mul]
  simp only [operatorAt_compose]
  have firstPositions :
      (layout.firstPorts.trans (leftJoin).position).trans placement.embedding.position =
        (binaryPrefixEmbedding ambient ambient).position.trans layout.overall :=
    Function.Embedding.ext layout.originalLeft
  have secondPositions :
      (layout.secondPorts.trans (rightJoin).position).trans placement.embedding.position =
        (binarySuffixEmbedding ambient ambient).position.trans layout.overall :=
    Function.Embedding.ext layout.originalRight
  rw [operatorAt_congr_ports _ _ firstPositions, operatorAt_congr_ports _ _ secondPositions]

/-- The same two-copy runtime word has the native source matrix in its original parallel banks. -/
lemma twoBankPreparation_eq_paddedWords {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (width + 1)) (layout : ConsecutiveBankPorts placement fits)
    (firstInputs : first.InputLayout) (secondInputs : second.InputLayout)
    (firstPrefix : first.PrefixLayout) (secondPrefix : second.PrefixLayout)
    (borrowed : CInputRef caller (.unsignedWord (width + 1))) (store : Store caller)
    (actual : (store.read borrowed).toNat = N)
    (leftFresh : placement.leftOrder.key ∉ borrowed.storageKeys)
    (leftNotRight : placement.rightOrder.key ∉ (readWord placement.leftOrder).storageKeys)
    (environment : oracles.Interpretation) :
    let expansion := OrderExpansion.canonical N positive
    let source := Native.padHigh ((intrinsic_within_capacity positive within).trans fits)
      (Intrinsic.circuit oracles expansion)
    twoBankPreparationOperator (oracles := oracles) placement borrowed first.record
      (first.operator environment) (second.operator environment) store =
        operatorAt (binaryLayout (ambient + ambient)) caller.quantumLayout layout.overall
          (fun i => (layout.overallDims i).symm)
          ((ConcreteCircuitAccess.pairConsecutiveCircuit source).matrix environment) := by
  let copied := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
  let children := ContextUnion.split separate (placement.embedding.store copied).1
  have reads := bankCopies_both_reads (oracles := oracles) placement borrowed store
    leftFresh leftNotRight
  rw [actual] at reads
  have firstWord := first.operator_eq_padded positive within fits layout.firstPorts
    (fun i => (layout.firstDims i).symm) layout.firstLogical environment children.1
    firstInputs firstPrefix reads.1
  have secondWord := second.operator_eq_padded positive within fits layout.secondPorts
    (fun i => (layout.secondDims i).symm) layout.secondLogical environment children.2
    secondInputs secondPrefix reads.2
  rw [pairedOperator_inputs placement borrowed store environment]
  change placement.embedding.liftUnitary
      ((rightJoin).liftUnitary (second.operator environment children.2) *
        (leftJoin).liftUnitary (first.operator environment children.1)) = _
  rw [firstWord, secondWord]
  exact pairedSource_ports placement fits _ environment layout

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
