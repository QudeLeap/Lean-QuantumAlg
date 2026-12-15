/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # Actual paid flags and physical start gates for one fixed bit position -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

private def readBit {kind : ProblemKind} {ctx : RuntimeCtx kind} (output : CWriteRef ctx .bit) :
    CInputRef ctx .bit := .storage output.toCStorageRef

/-- X and H choices occupy explicit output cells. The inverse bit reuses one temporary cell. -/
structure PrefixFlags {kind : ProblemKind} (ctx : RuntimeCtx kind) where
  inverse : CWriteRef ctx .bit
  x : CWriteRef ctx .bit
  h : CWriteRef ctx .bit

section StorePhase

private def prefixBitOp {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}
    (scratch : SlotScratch ctx width) (flags : PrefixFlags ctx) (line : Fin 4) :
    Σ input : CShape, ClassicalOp input .bit ctx ctx :=
  ![⟨.bit, .bit .not ctx (firstChoice scratch) flags.inverse⟩,
    ⟨.product .bit .bit, .bit .and ctx
      (.product (upperChoice scratch) (readBit flags.inverse)) flags.x⟩,
    ⟨.bit, .bit .not ctx (upperChoice scratch) flags.inverse⟩,
    ⟨.product .bit .bit, .bit .and ctx
      (.product (readBit flags.inverse) (firstChoice scratch)) flags.h⟩] line

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : SlotScratch ctx width)
    (order zero : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1)) (index : Fin (width + 1))

/-- The paid remainder and upper-bit extraction feed the two literal Boolean tests. -/
def prefixSelector (flags : PrefixFlags ctx) (allowAllocation : Bool := true) :
    Circuit model ctx ctx allowAllocation :=
  (checkLowest (model := model) (firstScratch scratch) order zero index allowAllocation).seq
    ((suffixBit (model := model) suffix scratch.upperLow scratch.upperSet oneBit
      allowAllocation).seq
        (Circuit.forRange 4 fun line =>
          BitWord.instruction (execution := model) (prefixBitOp scratch flags line).2
            allowAllocation))

end StorePhase

/-- One preexisting stored flag enables a native gate without any local allocation. -/
def prefixGate {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (choice : CInputRef ctx .bit) (target : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire target).dimension = 2)
    (operator : UnitaryOperator (Qubits 1)) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model) ctx ctx false :=
  .ifBit choice (.unitary (AlgorithmGate.Ratio.includeWord
      (Gate.singleQubitAt ctx.quantumLayout oracles operator target qubit)))
    (Circuit.id (model := .quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model)
      (allowAllocation := false) ctx)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
