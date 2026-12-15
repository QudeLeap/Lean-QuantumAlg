/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Paid
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Placement
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Placement
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

/-!
# Original short-DLP stage with actually paid group operands

The original Hadamard and inverse Fourier words retain their exact physical
positions. On the original sampler support the actual paid register writes
and the one declared query give the original full operator with the actual
complete Store and execution record.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)

/-- The old stage now obtains both group operands from its own paid classical prefix. -/
def paidStage : Circuit (model N) ctx ctx :=
  .seq (.seq (.unitary (preparationWord wires)) (paidQuery wires modulus parameter cells))
    (.unitary (readoutWord wires))

/-- The real stage retains the actual preparation, paid setup, query, and readout history. -/
def paidStageRecord (store : Store ctx) :
    Store ctx × (paidStage wires modulus parameter cells).Path :=
  let paid := paidQueryRecord wires modulus parameter cells store
  (paid.1, (((), paid.2), ()))

private def oldStageOperator (environment : (model N).Environment) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (Native.declaredMember N (stageWires wires) (store.read parameter)).matrix environment.quantum

private lemma operator_comp (environment : (model N).Environment) (store : Store ctx) :
    (readoutWord wires).matrix environment.quantum *
        (originalOperator wires parameter environment store *
          (preparationWord wires).matrix environment.quantum) =
      oldStageOperator wires parameter environment store := by
  exact placed_stage_operator wires environment (store.read parameter)

/-- The restored original operator acts on each supported input and full arbitrary Reference. -/
lemma paidStage_storeUnitaryRecord (input : Input N) (environment : (model N).Environment)
    (distinct : Function.Injective (StoredTarget.operandKey cells))
    (modulusFree : ∀ slot, StoredTarget.operandKey cells slot ∉ modulus.storageKeys) :
    Circuit.HasStoreUnitaryRecordOn (validInputs modulus parameter input)
      (paidStage wires modulus parameter cells) (paidStageRecord wires modulus parameter cells)
      (oldStageOperator wires parameter environment) environment := by
  let first : Circuit (model N) ctx ctx := .unitary (preparationWord wires)
  let paid := paidQuery wires modulus parameter cells
  let last : Circuit (model N) ctx ctx := .unitary (readoutWord wires)
  let firstRecord : Store ctx → Store ctx × first.Path := fun store => (store, ())
  let record := paidQueryRecord wires modulus parameter cells
  let lastRecord : Store ctx → Store ctx × last.Path := fun store => (store, ())
  let firstOp := fun _ : Store ctx => (preparationWord wires).matrix environment.quantum
  let paidOp := originalOperator wires parameter environment
  let lastOp := fun _ : Store ctx => (readoutWord wires).matrix environment.quantum
  let allowed := validInputs modulus parameter input
  have firstLaw : Circuit.HasStoreUnitaryRecordOn allowed first firstRecord firstOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine (Circuit.execute_unitary environment state (preparationWord wires)).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have paidLaw : Circuit.HasStoreUnitaryRecordOn allowed paid record paidOp environment :=
    paidQuery_storeUnitaryRecord wires modulus parameter cells input environment
      distinct modulusFree
  have lastLaw : Circuit.HasStoreUnitaryRecordOn (fun _ => True) last lastRecord lastOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine (Circuit.execute_unitary environment state (readoutWord wires)).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have firstTwo := Circuit.HasStoreUnitaryRecordOn.seq first paid firstRecord record
    firstOp paidOp environment allowed allowed firstLaw paidLaw (fun _ valid => valid)
  have complete := Circuit.HasStoreUnitaryRecordOn.seq (first.seq paid) last
    (Circuit.sequenceStoreRecord first paid firstRecord record) lastRecord
    (fun store => paidOp (firstRecord store).1 * firstOp store) lastOp environment
    allowed (fun _ => True) firstTwo lastLaw (fun _ _ => trivial)
  exact complete.congr_operator (fun store _ => operator_comp wires parameter environment store)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
