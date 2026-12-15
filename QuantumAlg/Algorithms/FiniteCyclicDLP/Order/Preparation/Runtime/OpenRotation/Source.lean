/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation.Record
import all QuantumAlg.Components.Gates.OpenControl.Semantics
import all QuantumAlg.Components.Gates.SingleQubit.Placement
import all QuantumAlg.Core.Base.Gate.Placement.Canonical
import all QuantumAlg.Core.Base.UnitaryCircuit.Realization.Native

/-! # The paid operator equals the original open-control word at its native ports -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Gate.OpenControl Execution

private lemma parallelPair_matrix_product (oracles : OracleModel)
    (environment : oracles.Interpretation) (controlOp targetOp : UnitaryOperator (Qubits 1)) :
    (parallelPair oracles controlOp targetOp).matrix environment =
      (targetGate oracles targetOp).matrix environment *
        (controlGate oracles controlOp).matrix environment := by
  let basis : layout.register.Index ≃ (Qubits 2).Index := QuantumSignature.qubitsIndexEquiv 2
  have reindexed : UnitaryOperator.reindex basis
      ((parallelPair oracles controlOp targetOp).matrix environment) =
      UnitaryOperator.reindex basis ((targetGate oracles targetOp).matrix environment *
        (controlGate oracles controlOp).matrix environment) := by
    rw [UnitaryOperator.unitaryOperator_reindex_mul]
    change (parallelPair oracles controlOp targetOp).binaryMatrix environment =
      (targetGate oracles targetOp).binaryMatrix environment *
        (controlGate oracles controlOp).binaryMatrix environment
    rw [parallelPair_binaryMatrix, targetGate_binaryMatrix, controlGate_binaryMatrix]
    apply Subtype.ext
    change HilbertOperator.tensor (m := 1) (n := 1) controlOp.val targetOp.val =
      HilbertOperator.tensor (1 : HilbertOperator (Qubits 1)) targetOp.val *
        HilbertOperator.tensor controlOp.val (1 : HilbertOperator (Qubits 1))
    rw [HilbertOperator.tensor_mul_tensor, one_mul, mul_one]
  have restored := congrArg (@UnitaryOperator.reindex (Qubits 2) layout.register basis.symm)
    reindexed
  rw [UnitaryOperator.unitaryOperator_reindex_cancel basis,
    UnitaryOperator.unitaryOperator_reindex_cancel basis] at restored
  exact restored

private lemma sourceRotation_matrix (oracles : OracleModel)
    (environment : oracles.Interpretation) (angle : Real) :
    let controlX := (controlGate oracles Gate.XOp).matrix environment
    let conditionalX := (cnot oracles).matrix environment
    let half (value : Real) := (targetGate oracles (rotYOp value)).matrix environment
    (rotY oracles angle).matrix environment =
      ((controlX * conditionalX) * half (-(angle / 2))) * conditionalX *
        (half (angle / 2) * controlX) := by
  dsimp only
  change (controlGate oracles Gate.XOp).matrix environment *
      ((cnot oracles).matrix environment *
        ((targetGate oracles (rotYOp (-(angle / 2)))).matrix environment *
          ((cnot oracles).matrix environment *
            (parallelPair oracles Gate.XOp (rotYOp (angle / 2))).matrix environment))) = _
  rw [parallelPair_matrix_product]
  simp only [mul_assoc]

section Physical

variable {count : Nat} (ambient : QuantumLayout count) (oracles : OracleModel)
    (control target : Fin count) (distinct : control ≠ target)
    (controlQubit : (ambient.wire control).dimension = 2)
    (targetQubit : (ambient.wire target).dimension = 2)

private def rotationPorts : Fin 2 ↪ Fin count :=
  (Gate.cnotApplication ambient control target distinct controlQubit targetQubit).embedding.position

private lemma rotationDimensions (port : Fin 2) :
    (Gate.OpenControl.layout.wire port).dimension =
      (ambient.wire (rotationPorts ambient control target distinct controlQubit targetQubit
        port)).dimension :=
  UnitaryCircuit.nativeDimensions
    (Gate.cnotApplication ambient control target distinct controlQubit targetQubit) port

/-- Place the existing original word at the same control and target used by its native CNOT. -/
def originalOpenRotation (angle : Real) : UnitaryCircuit AlgorithmGate.model oracles ambient :=
  UnitaryCircuit.placeAt Gate.OpenControl.layout ambient
    (rotationPorts ambient control target distinct controlQubit targetQubit)
    (rotationDimensions ambient control target distinct controlQubit targetQubit)
    (rotY oracles angle)

/-- The original native word has exactly these factors on the supplied ambient coordinates. -/
lemma originalOpenRotation_matrix (environment : oracles.Interpretation) (angle : Real) :
    let x := (Gate.singleQubitAt ambient oracles Gate.XOp control controlQubit).matrix environment
    let conditionalX := (Gate.cnotAt ambient oracles control target distinct
      controlQubit targetQubit).matrix environment
    let half (value : Real) := (Gate.singleQubitAt ambient oracles (rotYOp value)
      target targetQubit).matrix environment
    (originalOpenRotation ambient oracles control target distinct controlQubit targetQubit
      angle).matrix environment =
      ((x * conditionalX) * half (-(angle / 2))) * conditionalX * (half (angle / 2) * x) := by
  let application := Gate.cnotApplication ambient control target distinct controlQubit targetQubit
  let ports := rotationPorts ambient control target distinct controlQubit targetQubit
  let dimensions := rotationDimensions ambient control target distinct controlQubit targetQubit
  have cnotPlaced : UnitaryCircuit.operatorAt Gate.OpenControl.layout ambient ports dimensions
      ((cnot oracles).matrix environment) =
      (Gate.cnotAt ambient oracles control target distinct controlQubit targetQubit).matrix
        environment := by
    change UnitaryCircuit.operatorAt Gate.OpenControl.layout ambient ports dimensions
      (GateModel.Application.canonical AlgorithmGate.model .cnot).operator = (application).operator
    rw [GateModel.Application.gateApplication_canonical_operator]
    exact UnitaryCircuit.nativeApplication_operatorAt application
  dsimp only [ports, dimensions] at cnotPlaced
  dsimp only [originalOpenRotation]
  rw [UnitaryCircuit.placeAt_matrix, sourceRotation_matrix]
  simp only [UnitaryCircuit.operatorAt_mul, cnotPlaced, controlGate, targetGate,
    UnitaryCircuit.operatorAt_singleQubit]
  rfl

/-- Placing the original right-controlled word exchanges only the two physical argument ports. -/
lemma originalOpenRotation_eq_rotYRight (environment : oracles.Interpretation) (angle : Real) :
    let ports := rotationPorts ambient control target distinct controlQubit targetQubit
    let dimensions := rotationDimensions ambient control target distinct controlQubit targetQubit
    let reversed := Gate.OpenControl.swappedPosition.trans ports
    let reversedDimensions : ∀ index, (Gate.OpenControl.layout.wire index).dimension =
      (ambient.wire (reversed index)).dimension :=
        fun index => (Gate.OpenControl.swappedDimensions index).trans
          (dimensions (Gate.OpenControl.swappedPosition index))
    (originalOpenRotation ambient oracles control target distinct controlQubit targetQubit
      angle).matrix environment =
      (UnitaryCircuit.placeAt Gate.OpenControl.layout ambient reversed reversedDimensions
        (Gate.OpenControl.rotYRight oracles angle)).matrix environment := by
  intro ports dimensions reversed reversedDimensions
  have twice (index : Fin 2) : swappedPosition (swappedPosition index) = index := by
    fin_cases index <;> rfl
  have onto : Function.Surjective swappedPosition := fun index => ⟨swappedPosition index, twice _⟩
  have selected (basis : ambient.Basis) :
      UnitaryCircuit.selectedInput Gate.OpenControl.layout ambient ports dimensions basis =
        UnitaryCircuit.basisAt Gate.OpenControl.layout Gate.OpenControl.layout
          swappedPosition swappedDimensions
          (UnitaryCircuit.selectedInput Gate.OpenControl.layout ambient reversed
            reversedDimensions basis) := by
    funext index
    apply Fin.ext
    change (basis (ports index)).val = (basis (ports (swappedPosition
      (swappedPosition index)))).val
    rw [twice]
  have sameWires : (Finset.univ : Finset (Fin 2)).map reversed = Finset.univ.map ports := by
    ext wire
    constructor
    · intro member
      obtain ⟨port, _, same⟩ := Finset.mem_map.mp member
      exact Finset.mem_map.mpr ⟨swappedPosition port, Finset.mem_univ _, same⟩
    · intro member
      obtain ⟨port, _, same⟩ := Finset.mem_map.mp member
      refine Finset.mem_map.mpr ⟨swappedPosition port, Finset.mem_univ _, ?_⟩
      change ports (swappedPosition (swappedPosition port)) = wire
      rwa [twice]
  change (UnitaryCircuit.placeAt Gate.OpenControl.layout ambient ports dimensions
    (rotY oracles angle)).matrix environment =
    (UnitaryCircuit.placeAt Gate.OpenControl.layout ambient reversed reversedDimensions
      (UnitaryCircuit.placeAt Gate.OpenControl.layout Gate.OpenControl.layout
        swappedPosition swappedDimensions (rotY oracles angle))).matrix environment
  rw [UnitaryCircuit.placeAt_matrix, UnitaryCircuit.placeAt_matrix, UnitaryCircuit.placeAt_matrix]
  apply Subtype.ext
  funext row column
  rw [UnitaryCircuit.operatorAt_entry, UnitaryCircuit.operatorAt_entry,
    UnitaryCircuit.operatorAt_entry_of_surjective _ _ _ _ onto,
    ← selected row, ← selected column, sameWires]

end Physical

variable {control target : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (separate : RuntimeCtx.StorageDisjoint control target)
    (one : CInputRef target (.unsignedWord 1))
    (denominator : CInputRef target (.unsignedWord width))
    (controlWire : Fin control.systemCount) (targetWire : Fin target.systemCount)
    (controlQubit : (control.quantumLayout.wire controlWire).dimension = 2)
    (targetQubit : (target.quantumLayout.wire targetWire).dimension = 2)

/-- The actual five-layer action is the original placed native word at the Store-selected angle. -/
lemma openRotationOperator_eq_sourceWord (environment : oracles.Interpretation)
    (store : Store (control.disjointUnion target separate)) :
    let pair := control.disjointUnion target separate
    let site := joinedRotation separate one denominator controlWire targetWire controlQubit
      targetQubit
    let angle := AlgorithmGate.Ratio.angle
      (store.read site.one).toNat (store.read site.denominator).toNat
    openRotationOperator separate one denominator controlWire targetWire controlQubit
      targetQubit environment store =
      (originalOpenRotation pair.quantumLayout oracles site.left site.right site.different
        site.leftDim site.rightDim angle).matrix environment := by
  dsimp only
  rw [openRotationOperator_eq_factors, originalOpenRotation_matrix]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
