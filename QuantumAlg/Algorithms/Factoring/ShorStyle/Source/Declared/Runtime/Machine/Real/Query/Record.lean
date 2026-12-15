/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution

/-!
# Full actual stored-base unitary law for the capacity Shor observation

The real sequence records the one selected word between the two fixed native
layers. Both layers and the declared ordinary query act on the same physical
bank. The exact product acts beside any external Reference and preserves the
complete Store and service history.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (wires : (layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width))
    (environment : (model width).Environment)

private def preparationWord : UnitaryCircuit AlgorithmGate.model
    (DeclaredSource.model width (2 * width)) ctx.quantumLayout :=
  unitaryOfEqualWires (layout width) ctx.quantumLayout wires
    (DeclaredSource.initialLayer width (2 * width))

private def transformWord : UnitaryCircuit AlgorithmGate.model
    (DeclaredSource.model width (2 * width)) ctx.quantumLayout :=
  unitaryOfEqualWires (layout width) ctx.quantumLayout wires
    (DeclaredSource.readoutLayer width (2 * width))

/-- The genuine chronological path records exactly the stored query token. -/
def path (store : Store ctx) : (code wires base).Path :=
  (((), (descriptor wires base).readWord store), ())

/-- Exact transported source operator of the complete member on the actual wires. -/
def operator (store : Store ctx) : UnitaryOperator ctx.register :=
  (unitaryOfEqualWires (layout width) ctx.quantumLayout wires
    (DeclaredSource.circuit width (2 * width)
      ((descriptor wires base).readWord store))).matrix environment.quantum

private lemma product_eq (store : Store ctx) :
    (transformWord wires).matrix environment.quantum *
        ((descriptor wires base).localOperator environment store *
          (preparationWord wires).matrix environment.quantum) =
      operator wires base environment store := by
  rw [invoke_operator wires base environment store]
  unfold preparationWord transformWord operator
  simp only [unitaryOfEqualWires_matrix, DeclaredSource.circuit, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- The actual three-stage execution preserves every input block and its full old history. -/
lemma code_record :
    Circuit.HasStoreUnitaryRecordOn (fun _ => True) (code wires base)
      (fun store => (store, path wires base store)) (operator wires base environment)
      environment := by
  let first := prepare wires
  let query := invoke wires base
  let last := transform wires
  let firstRecord : Store ctx → Store ctx × first.Path := fun store => (store, ())
  let queryRecord : Store ctx → Store ctx × query.Path :=
    fun store => (store, (descriptor wires base).readWord store)
  let lastRecord : Store ctx → Store ctx × last.Path := fun store => (store, ())
  let firstOp := fun _ : Store ctx => (preparationWord wires).matrix environment.quantum
  let lastOp := fun _ : Store ctx => (transformWord wires).matrix environment.quantum
  let queryOp := fun store => (descriptor wires base).localOperator environment store
  have firstLaw : Circuit.HasStoreUnitaryRecordOn (fun _ => True) first firstRecord firstOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine (Circuit.execute_unitary environment state (preparationWord wires)).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have queryLaw : Circuit.HasStoreUnitaryRecordOn (fun _ => True) query queryRecord queryOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine (invoke_execute wires base environment reference state).trans ?_
    unfold OracleModel.WordQuery.execute
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have lastLaw : Circuit.HasStoreUnitaryRecordOn (fun _ => True) last lastRecord lastOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine (Circuit.execute_unitary environment state (transformWord wires)).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have initial := Circuit.HasStoreUnitaryRecordOn.seq first query firstRecord queryRecord
    firstOp queryOp environment (fun _ => True) (fun _ => True) firstLaw queryLaw
    (fun _ _ => trivial)
  have complete := Circuit.HasStoreUnitaryRecordOn.seq (first.seq query) last
    (Circuit.sequenceStoreRecord first query firstRecord queryRecord) lastRecord
    (fun store => queryOp (firstRecord store).1 * firstOp store) lastOp environment
    (fun _ => True) (fun _ => True) initial lastLaw (fun _ _ => trivial)
  exact complete.congr_operator (fun store _ => product_eq wires base environment store)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
