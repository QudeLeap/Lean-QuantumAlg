/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Code

/-!
# Actual native children in the common hybrid correction program

Native sparse arithmetic supplies two actual fixed unitary instructions to the
same program used by runtime arithmetic. Their paths are retained, their quantum
matrices act on the complete existing ambient bank, and the enclosing allocation
permission is preserved. A dagger, when appropriate, is supplied only for the
native unitary child; no classical execution history is inverted.
-/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid

noncomputable section

open QuantumAlg Execution EncodedBit

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}

/-- An actual native child records its Unit path and retains every classical source. -/
def nativeRecord (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (store : Store ctx) : Store ctx ×
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := allowAllocation) program).Path :=
  (store, ())

/-- The same actual native instruction acts beside arbitrary external Reference and history. -/
lemma native_hasRecord
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (StoredBits.model services).Environment) :
    HasRecord
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := allowAllocation) program)
      (nativeRecord (services := services) (allowAllocation := allowAllocation) program)
      (fun _ => program.matrix environment.quantum) environment := by
  intro Reference History historyFinite state
  exact (Circuit.execute_unitary environment state program).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- Native children retain every actual classical structural read without an initial-value
premise. -/
lemma nativeRecord_other
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape) :
    (nativeRecord (services := services) (allowAllocation := allowAllocation)
      program store).1.read observed = store.read observed := rfl

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
  (saved : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (saved.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- Two genuine native instructions use the same fixed code and paid full-mask feedback. -/
lemma nativeStages_hasRecord
    (forward reverse : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) :
    HasRecord
      (code physical sameWires computed control saved different mask scratch
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) forward)
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) reverse))
      (record physical sameWires computed control saved different mask scratch
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) forward)
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) reverse)
        (nativeRecord (services := services) (allowAllocation := allowAllocation) forward)
        (nativeRecord (services := services) (allowAllocation := allowAllocation) reverse))
      (operator physical sameWires computed control saved different mask scratch
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) forward)
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) reverse)
        (nativeRecord (services := services) (allowAllocation := allowAllocation) forward)
        (nativeRecord (services := services) (allowAllocation := allowAllocation) reverse)
        (fun _ => forward.matrix environment.quantum)
        (fun _ => reverse.matrix environment.quantum) environment)
      environment :=
  code_hasRecord physical sameWires computed control saved different mask scratch _ _ _ _ _ _
    environment separate (native_hasRecord (allowAllocation := allowAllocation) forward environment)
    (native_hasRecord (allowAllocation := allowAllocation) reverse environment)

end

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid
