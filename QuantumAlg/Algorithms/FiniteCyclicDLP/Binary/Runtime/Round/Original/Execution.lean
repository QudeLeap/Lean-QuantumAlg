/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Word
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.OriginalRecord
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support

/-! # The original Born operator is the one executed before the actual paid readout -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution UnitaryCircuit

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G

private def originalNativeOperator
    (layout : (geom).layout.wires = ctx.quantumLayout.wires) : UnitaryOperator ctx.register :=
  (unitaryOfEqualWires (geom).layout ctx.quantumLayout layout
    (Binary.Circuit.circuit source (OrderExecution.canonicalExpansion source))).matrix
      (Binary.Oracle.interpretation source)

private lemma native_operator_product
    (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    (within : source.order < 2 ^ ((geom).orderWidth + 1)) :
    let environment := sourceEnvironment (geom) source rfl
    let fourier := (unitaryOfEqualWires (geom).layout ctx.quantumLayout layout
      (inverseFourierWord (geom))).matrix environment.quantum
    let query := (unitaryOfEqualWires (geom).layout ctx.quantumLayout layout
      (oracleWord (geom))).matrix environment.quantum
    fourier * (query * sourcePreparation layout source.order_pos within fits environment.quantum) =
      originalNativeOperator source layout := by
  dsimp only
  let place := equalWiresPlacement (geom).layout ctx.quantumLayout layout
  let meaning := Binary.Oracle.interpretation source
  let prep := Binary.Circuit.preparations source (OrderExecution.canonicalExpansion source)
  let query := Binary.Oracle.circuit AlgorithmGate.model source
  let fourier := Binary.Circuit.inverseQFTs source
  have prepared := paidSourceWord_original source fits within
  have transformed := inverseFourierWord_original source
  change place.liftOperator ((inverseFourierWord (geom)).matrix meaning) *
      (place.liftOperator (query.matrix meaning) *
        place.liftOperator ((phaseWorkspaceWord (geom)
          (paidSourceWord (geom) source.order_pos within fits)).matrix meaning)) =
    place.liftOperator ((Binary.Circuit.circuit source
      (OrderExecution.canonicalExpansion source)).matrix meaning)
  rw [prepared, transformed]
  change place.liftOperator (fourier.matrix meaning) *
      (place.liftOperator (query.matrix meaning) * place.liftOperator (prep.matrix meaning)) =
    place.liftOperator (((prep.seq query).seq fourier).matrix meaning)
  rw [UnitaryCircuit.seq_matrix, UnitaryCircuit.seq_matrix]
  have initial := QuantumLayout.Embedding.embedding_lift_mul place
    (query.matrix meaning) (prep.matrix meaning)
  have final := QuantumLayout.Embedding.embedding_lift_mul place (fourier.matrix meaning)
    (query.matrix meaning * prep.matrix meaning)
  exact (congrArg (fun op => place.liftOperator (fourier.matrix meaning) * op)
    initial.symm).trans final.symm

private lemma retained_unitary {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (code : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (allowed : Store ctx → Prop) :
    Circuit.HasStoreUnitaryRecordOn allowed
      (Circuit.unitary (allowAllocation := true) (operations := operations)
        (classicalOracles := services) code) (fun store => (store, ()))
      (fun _ => code.matrix environment.quantum) environment := by
  intro Reference History finite state ready
  unfold Circuit.ExecutesStoreUnitaryRecord
  exact (Circuit.execute_unitary (allowAllocation := true) environment state code).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The preparation, real query and inverse Fourier word execute with the original full operator.
Every previous measurement and borrowed field is still readable in the actual returned Store. -/
lemma native_header_original
    (prepare : Circuit m ctx ctx) (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (order : CInputRef ctx (.unsignedWord ((geom).orderWidth + 1)))
    (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    (within : source.order < 2 ^ ((geom).orderWidth + 1))
    (path : Store ctx → prepare.Path)
    (prepared : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read order).toNat = source.order) prepare
      (fun store => (store, path store)) (fun _ => sourcePreparation layout source.order_pos
        within fits (Binary.Oracle.interpretation source)) (sourceEnvironment (geom) source rfl)) :
    let header := (prepare.seq (queryCode (G := G) layout)).seq (fourierCode (G := G) layout)
    Circuit.HasStoreUnitaryRecordOn (fun store => (store.read order).toNat = source.order)
      header (fun store => (store, ((path store, ()), ())))
      (fun _ => originalNativeOperator source layout) (sourceEnvironment (geom) source rfl) := by
  let environment := sourceEnvironment (geom) source rfl
  let allowed (store : Store ctx) := (store.read order).toNat = source.order
  let query := unitaryOfEqualWires (geom).layout ctx.quantumLayout layout (oracleWord (geom))
  let fourier := unitaryOfEqualWires (geom).layout ctx.quantumLayout layout
    (inverseFourierWord (geom))
  let running := sourcePreparation layout source.order_pos within fits environment.quantum
  have queried := Circuit.HasStoreUnitaryRecordOn.seq prepare (queryCode (G := G) layout)
    (fun store => (store, path store)) (fun store => (store, ())) (fun _ => running)
    (fun _ => query.matrix environment.quantum) environment allowed allowed prepared
    (retained_unitary query environment allowed) (fun _ live => live)
  have transformed := Circuit.HasStoreUnitaryRecordOn.seq
    (prepare.seq (queryCode (G := G) layout)) (fourierCode (G := G) layout)
    (fun store => (store, (path store, ()))) (fun store => (store, ()))
    (fun _ => query.matrix environment.quantum * running)
    (fun _ => fourier.matrix environment.quantum) environment allowed allowed queried
    (retained_unitary fourier environment allowed) (fun _ live => live)
  exact transformed.congr_operator (fun _ _ => native_operator_product source layout fits within)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
