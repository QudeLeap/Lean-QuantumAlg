/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.OwnedBank

/-! # Build one original-width paid bank on actual caller-owned wires and classical fields -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} (owned : OwnedTarget ctx (width + 1))

private def logicalPosition : Fin (width + 1) ↪ Fin ctx.systemCount :=
  ⟨owned.contextPosition, owned.ownedTarget_contextPosition_injective⟩

/-- The native open and parallel H words now share the actual original owned quantum bank. -/
def Bank.onOwned
    (order zero one : CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CWriteRef ctx (.unsignedWord 1))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (scratch : SlotScratch ctx width)
    (hCells : Cells ctx (copyShapes (width + 1))) (hDistinct : hCells.Distinct)
    (negated selectX : Fin (width + 1) → CWriteRef ctx .bit)
    (splitFields : ∀ index, oneBit.key ≠ (suffix index).key) : Bank ctx width where
  order := order
  zero := zero
  one := one
  oneBit := oneBit
  suffix := suffix
  scratch := scratch
  prefixFlags index := ⟨negated index, selectX index, workspaceBit hCells index⟩
  position := logicalPosition owned
  qubit := owned.ownedTarget_contextPosition_qubit
  openRotation pair := OpenRotationPlacement.onOwnedBank owned pair.1 pair.2.val
    (ne_of_lt pair.2.property) oneBit.toCStorageRef (suffix pair.1).toCStorageRef
    (splitFields pair.1)
  lowHadamards := ⟨owned, hCells, hDistinct⟩
  hadamardFlags _ := rfl
  hadamardWires := owned.ownedTarget_contextPosition_wire

/-- On the original bank, logical exponent bit zero is the trailing physical wire. -/
def littleEndianOwnedTarget (bank : OwnedBank ctx) (fits : width + 1 ≤ bank.count)
    (qubit : ∀ wire, (bank.layout.wire wire).dimension = 2) :
    OwnedTarget ctx (width + 1) :=
  bank.target
    ⟨fun bit => WireAddress.littleEndianWire ⟨bit.val, bit.isLt.trans_le fits⟩,
      fun _ _ same =>
        Fin.ext (congrArg (fun index : Fin bank.count => index.val)
          (WireAddress.bitIndex_injective (n := bank.count) same))⟩
    (fun _ => qubit _)


private def liftWrite {source caller : RuntimeCtx .quantum} {shape : CShape}
    (placement : ContextEmbedding source caller) (ref : CWriteRef source shape) :
    CWriteRef caller shape :=
  ContextPermutation.writable placement.covers
    (ContextUnion.writeLeft placement.separate
      (ContextRelabeling.writable placement.keys placement.physical ref))

/-- The real copied-order destinations are obtained from the existing caller embedding. -/
def BankPlacement.atEmbedding {left right caller : RuntimeCtx .quantum}
    {separate : RuntimeCtx.StorageDisjoint left right} {first : Bank left width}
    {second : Bank right width}
    (placement : ContextEmbedding (left.disjointUnion right separate) caller) :
    BankPlacement separate first second caller where
  embedding := placement
  leftOrder := liftWrite placement (ContextUnion.writeLeft separate first.order)
  rightOrder := liftWrite placement (ContextUnion.writeRight separate second.order)
  leftRead := rfl
  rightRead := rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
