/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard
import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Context.Union.References

/-! # Two actual parallel preparation banks share the borrowed order through paid copies -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines

noncomputable section

private abbrev BankModel (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model

/-- The existing bank supplies its own local words, slot flags, and original qubit positions. -/
structure Bank (ctx : RuntimeCtx .quantum) (width : Nat) where
  order : CWriteRef ctx (.unsignedWord (width + 1))
  zero : CWriteRef ctx (.unsignedWord (width + 1))
  one : CWriteRef ctx (.unsignedWord (width + 1))
  oneBit : CWriteRef ctx (.unsignedWord 1)
  suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1))
  scratch : SlotScratch ctx width
  prefixFlags : Fin (width + 1) → PrefixFlags ctx
  position : Fin (width + 1) ↪ Fin ctx.systemCount
  qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2
  openRotation : ∀ pair : SlotPair width, OpenRotationPlacement
    (position pair.1) (position pair.2.val) (readWord oneBit) (readWord (suffix pair.1))
  lowHadamards : PrefixHadamards ctx (width + 1)
  hadamardFlags : ∀ index, (prefixFlags index).h =
    Gate.ClassicalMask.workspaceBit lowHadamards.cells index
  hadamardWires : ∀ index, ctx.quantumLayout.wire (position index) =
    lowHadamards.target.layout.wire (lowHadamards.target.position index)

variable {oracles : OracleModel} {ctx : RuntimeCtx .quantum} {width : Nat}

private def Bank.constants (bank : Bank ctx width) :
    Circuit (BankModel width oracles) ctx ctx false :=
  (ConstantWord.circuit (model := BankModel width oracles) bank.zero 0 false).seq
    ((ConstantWord.circuit bank.one 1 false).seq (ConstantWord.circuit bank.oneBit 1 false))

private def Bank.initialXSlot (bank : Bank ctx width) (index : Fin (width + 1)) :
    Circuit (BankModel width oracles) ctx ctx false :=
  let flags := bank.prefixFlags index
  (prefixSelector (model := BankModel width oracles) bank.scratch (readWord bank.order)
    (readWord bank.zero) (bank.suffix index) (readWord bank.oneBit) index flags false).seq
      (.embed (ContextEmbedding.identity ctx)
        (prefixGate (.storage flags.x.toCStorageRef) (bank.position index) (bank.qubit index)
          Gate.XOp))

/-- The original X word, parallel low H word, and ordered gaps form the literal bank body. -/
def Bank.circuit (bank : Bank ctx width) : Circuit (BankModel width oracles) ctx ctx false :=
  ((bank.constants (oracles := oracles)).seq
    (suffixScan (model := BankModel width oracles) (readWord bank.order) bank.suffix false)).seq
      ((Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).seq
        ((bank.lowHadamards.circuit (oracles := oracles) (width := width + 1)).seq
          (paidGapSlots bank.scratch (readWord bank.order) (readWord bank.zero) (readWord bank.one)
            bank.suffix (readWord bank.oneBit) bank.position bank.qubit bank.openRotation false)))

section Paired

variable {left right caller : RuntimeCtx .quantum}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}

/-- The caller's two writable order cells are the actual local cells of the two banks. -/
structure BankPlacement (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Bank left width) (second : Bank right width) (caller : RuntimeCtx .quantum) where
  embedding : ContextEmbedding (left.disjointUnion right separate) caller
  leftOrder : CWriteRef caller (.unsignedWord (width + 1))
  rightOrder : CWriteRef caller (.unsignedWord (width + 1))
  leftRead : embedding.input (ContextUnion.inputLeft separate (readWord first.order)) =
    readWord leftOrder
  rightRead : embedding.input (ContextUnion.inputRight separate (readWord second.order)) =
    readWord rightOrder

variable (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))

/-- Both writable bank cells are filled by native copies in the caller's existing context. -/
def bankCopies : Circuit (BankModel width oracles) caller caller false :=
  (BitWord.instruction (execution := BankModel width oracles)
    (loadSuffix borrowed placement.leftOrder) false).seq
      (BitWord.instruction (execution := BankModel width oracles)
        (loadSuffix borrowed placement.rightOrder) false)

/-- The embedded pair preserves the original workspace frame and native parallel layer. -/
def twoBankPreparation : Circuit (BankModel width oracles) caller caller false :=
  (bankCopies placement borrowed).seq (.embed placement.embedding
    (.parallelQuantum ClassicalOracleModel.ServiceJoin.emptyJoin separate first.circuit
      second.circuit))

end Paired

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
