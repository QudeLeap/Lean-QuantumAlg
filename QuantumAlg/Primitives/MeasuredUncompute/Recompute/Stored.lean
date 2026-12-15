/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute

/-!
# Actual recomputation around paid stored-mask feedback

The native recomputation and its literal dagger are fixed before execution.
Between them, real one-bit copies select the fixed Z/identity arms. The exact
joint-state equation retains the original mask, scratch overwrites and every
chronological path [LYL+26, sec_point_add/sec_point_add.tex:85-105].
-/

namespace QuantumAlg.MeasuredUncompute.StoredRecompute

noncomputable section

open QuantumAlg Execution EncodedBit

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
  (word : EncodedBit.Word encoding width)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- A fixed native instruction has an explicit execution model and actual unit path. -/
def nativeCode (body : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :
    Circuit (StoredBits.model services) ctx ctx :=
  .unitary (StoredPhase.nativeAt physical sameWires body)

/-- The actual paid feedback precedes the literal inverse native instruction. -/
def tailCode : Circuit (StoredBits.model services) ctx ctx :=
  .seq (StoredPhase.code physical sameWires word mask scratch)
    (nativeCode physical sameWires (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty)))

/-- The native unitary and its dagger are stored syntax around the paid feedback. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  .seq (nativeCode physical sameWires compute)
    (tailCode physical sameWires compute word mask scratch)

/-- The actual feedback and inverse have their complete chronological path. -/
def tailRecord (store : Store ctx) : Store ctx ×
    (tailCode (services := services) physical sameWires compute word mask scratch).Path :=
  let middle := StoredBits.record (StoredPhase.native physical sameWires word)
    (StoredPhase.inputs mask) scratch store
  (middle.1, (middle.2, ()))

/-- The actual record retains both unitary paths and the complete paid middle path. -/
def record (store : Store ctx) : Store ctx ×
    (code (services := services) physical sameWires compute word mask scratch).Path :=
  let result := tailRecord physical sameWires compute word mask scratch store
  (result.1, ((), result.2))

private lemma nativeAt_seq_matrix
    (first second : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (StoredPhase.nativeAt physical sameWires (first.seq second)).matrix environment =
      (StoredPhase.nativeAt physical sameWires second).matrix environment *
        (StoredPhase.nativeAt physical sameWires first).matrix environment := by
  simp only [StoredPhase.nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

private lemma nativeCode_execute
    (body : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (nativeCode (services := services) physical sameWires body).execute
      environment Reference state =
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires body).matrix environment.quantum)
          (1 : UnitaryOperator Reference)).mapClassical
            (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) := by
  exact (Circuit.execute_unitary environment state
    (StoredPhase.nativeAt physical sameWires body)).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

private lemma tail_execute
    (separate : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (tailCode physical sameWires compute word mask scratch).execute
          environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires
          ((Word.PhaseCorrection.program physical .empty word
            (fun index => ((entry.1.read mask).bitGet index).toBool)).seq
              (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty)))).matrix
                environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
                  (fun entry =>
                    let result := tailRecord physical sameWires compute word mask scratch entry.1
                    (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services)
    (StoredPhase.code physical sameWires word mask scratch)
    (nativeCode physical sameWires
      (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty)))
    (StoredBits.record (StoredPhase.native physical sameWires word)
      (StoredPhase.inputs mask) scratch)
    (fun store => (store, ()))
    (fun store => (StoredPhase.nativeAt physical sameWires
      (Word.PhaseCorrection.program physical .empty word
        (fun index => ((store.read mask).bitGet index).toBool))).matrix environment.quantum)
    (fun _ => (StoredPhase.nativeAt physical sameWires
      (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty))).matrix environment.quantum)
    environment
    (fun reference _ _ initial =>
      StoredPhase.code_execute physical sameWires word mask scratch separate
        environment reference initial)
    (fun reference _ _ initial => by
      exact (nativeCode_execute physical sameWires
        (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty))
        environment reference initial).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl))
    Reference state
  simp only [nativeAt_seq_matrix]
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Full CQ execution equals the original recompute/phase/dagger operator for each original mask. -/
lemma code_execute
    (separate : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires compute word mask scratch).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires
          (Recompute.program physical compute word
            (fun index => ((entry.1.read mask).bitGet index).toBool))).matrix
              environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                let result := record physical sameWires compute word mask scratch entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services)
    (nativeCode physical sameWires compute)
    (tailCode physical sameWires compute word mask scratch)
    (fun store => (store, ()))
    (tailRecord physical sameWires compute word mask scratch)
    (fun _ => (StoredPhase.nativeAt physical sameWires compute).matrix environment.quantum)
    (fun store => (StoredPhase.nativeAt physical sameWires
      ((Word.PhaseCorrection.program physical .empty word
        (fun index => ((store.read mask).bitGet index).toBool)).seq
          (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty)))).matrix
            environment.quantum)
    environment
    (fun reference _ _ initial => by
      exact (nativeCode_execute physical sameWires compute
        environment reference initial).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl))
    (fun reference _ _ initial => tail_execute physical sameWires compute word mask scratch
      separate environment reference initial)
    Reference state
  simp only [Recompute.program, nativeAt_seq_matrix] at actual ⊢
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The same actual scratch is zero after feedback and remains zero after the dagger. -/
lemma record_scratch_zero (store : Store ctx) :
    ((record (services := services) physical sameWires compute word mask scratch store).1.read
      (.storage scratch.toCStorageRef)).toBool = false :=
  StoredBits.record_scratch_zero (StoredPhase.native physical sameWires word)
    (StoredPhase.inputs mask) scratch store

/-- Every separate structural Store reference survives the complete actual sequence. -/
lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (record (services := services) physical sameWires compute word mask scratch store).1.read
      observed = store.read observed :=
  StoredBits.record_other (StoredPhase.native physical sameWires word)
    (StoredPhase.inputs mask) scratch store observed separate

end

end QuantumAlg.MeasuredUncompute.StoredRecompute
