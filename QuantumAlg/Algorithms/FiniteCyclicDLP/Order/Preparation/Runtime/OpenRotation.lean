/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Rotation
import all QuantumAlg.Core.Execution.Context.Union.Basis
import all QuantumAlg.Core.Execution.Context.Union.References
import all QuantumAlg.Core.Base.Classical.Oracle.Composition

/-! # The original five layers of an open-controlled paid rotation

The target reads the integer operand in its actual scope. The first
half-angle runs in parallel with the disjoint control X. The two CNOTs,
negative half-angle and final control X keep the original chronological order.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {control target : RuntimeCtx .quantum} {width : Nat}
    {oracles : OracleModel} {operations : ClassicalOpModel}

/-- The first dependency layer is a literal parallel node. -/
def openRotationStart (separate : RuntimeCtx.StorageDisjoint control target)
    (one : CInputRef target (.unsignedWord 1))
    (denominator : CInputRef target (.unsignedWord width))
    (controlWire : Fin control.systemCount) (targetWire : Fin target.systemCount)
    (controlQubit : (control.quantumLayout.wire controlWire).dimension = 2)
    (targetQubit : (target.quantumLayout.wire targetWire).dimension = 2) :
    let pair := control.disjointUnion target separate
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 width) oracles operations)
      pair pair false :=
  .parallelQuantum ClassicalOracleModel.ServiceJoin.emptyJoin separate
    (.unitary (AlgorithmGate.Ratio.includeWord
      (Gate.singleQubitAt control.quantumLayout oracles Gate.XOp controlWire controlQubit)))
    (rotation one denominator 1 targetWire targetQubit)

/-- The four remaining dependency layers consume the same right-child operands. -/
def openRotationTail {ctx : RuntimeCtx .quantum}
    (one : CInputRef ctx (.unsignedWord 1)) (denominator : CInputRef ctx (.unsignedWord width))
    (left right : Fin ctx.systemCount) (different : left ≠ right)
    (leftQubit : (ctx.quantumLayout.wire left).dimension = 2)
    (rightQubit : (ctx.quantumLayout.wire right).dimension = 2) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 width) oracles operations) ctx ctx false :=
  let cnot := AlgorithmGate.Ratio.includeWord
    (Gate.cnotAt ctx.quantumLayout oracles left right different leftQubit rightQubit)
  let finalX := AlgorithmGate.Ratio.includeWord
    (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp left leftQubit)
  .seq (.unitary cnot) (.seq (rotation one denominator 2 right rightQubit)
    (.seq (.unitary cnot) (.unitary finalX)))

/-- Caller coordinates shared by the rotation circuit, its record and its matrix law. -/
private structure JoinedRotation (ctx : RuntimeCtx .quantum) (width : Nat) where
  one : CInputRef ctx (.unsignedWord 1)
  denominator : CInputRef ctx (.unsignedWord width)
  left : Fin ctx.systemCount
  right : Fin ctx.systemCount
  different : left ≠ right
  leftDim : (ctx.quantumLayout.wire left).dimension = 2
  rightDim : (ctx.quantumLayout.wire right).dimension = 2

private def joinedRotation (separate : RuntimeCtx.StorageDisjoint control target)
    (one : CInputRef target (.unsignedWord 1))
    (denominator : CInputRef target (.unsignedWord width))
    (controlWire : Fin control.systemCount) (targetWire : Fin target.systemCount)
    (controlQubit : (control.quantumLayout.wire controlWire).dimension = 2)
    (targetQubit : (target.quantumLayout.wire targetWire).dimension = 2) :
    JoinedRotation (control.disjointUnion target separate) width where
  one := ContextUnion.inputRight separate one
  denominator := ContextUnion.inputRight separate denominator
  left := ContextUnion.leftPosition control target separate controlWire
  right := ContextUnion.rightPosition control target separate targetWire
  different := ContextUnion.contextUnion_positions_ne control target separate controlWire targetWire
  leftDim := (ContextUnion.contextUnion_left_dimension control target separate
    controlWire).trans controlQubit
  rightDim := (ContextUnion.contextUnion_right_dimension control target separate
    targetWire).trans targetQubit

/-- The two operands stay in the target child while the first X uses the control child. -/
def openRotation (separate : RuntimeCtx.StorageDisjoint control target)
    (one : CInputRef target (.unsignedWord 1))
    (denominator : CInputRef target (.unsignedWord width))
    (controlWire : Fin control.systemCount) (targetWire : Fin target.systemCount)
    (controlQubit : (control.quantumLayout.wire controlWire).dimension = 2)
    (targetQubit : (target.quantumLayout.wire targetWire).dimension = 2) :
    let pair := control.disjointUnion target separate
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 width) oracles operations)
      pair pair false :=
  let site := joinedRotation separate one denominator controlWire targetWire controlQubit
    targetQubit
  .seq (openRotationStart separate one denominator controlWire targetWire controlQubit targetQubit)
    (openRotationTail site.one site.denominator site.left site.right site.different
      site.leftDim site.rightDim)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
