/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Record

/-!
# Exact returned records and operators after paid inverse preparation

The complete producer return feeds the original Clean operator. True lexical
freshness preserves every original caller read; no inverse-read premise is
introduced. The full block equation retains arbitrary references and histories.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- Both actual lexical pushes preserve every transported original read. -/
lemma entered_read (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape) :
    (entered store width).read (under input width) = store.read input := by
  unfold entered under
  rw [Store.read_pushWorkspace_underWorkspace]
  exact Store.read_pushWorkspace_underWorkspace store _ _ _ input

/-- The real private status bit is fresh for every original caller reference. -/
lemma status_fresh {shape : CShape} (input : CInputRef ctx shape) :
    (statusCell ctx width).key ∉ (under input width).storageKeys := by
  change (inverseCtx ctx width).canonicalFreshKey ∉
    ((Row.underWeight input width).underWorkspace
      (inverseCtx ctx width).canonicalFreshKey .bit
      (inverseCtx ctx width).canonicalFreshKey_fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => (inverseCtx ctx width).canonicalFreshKey_fresh
    ((Row.underWeight input width).storageKeys_subset_context present)

/-- The real inverse cell stays fresh under the second lexical allocation. -/
lemma inverse_fresh {shape : CShape} (input : CInputRef ctx shape) :
    (inverseCell ctx width).key ∉ (under input width).storageKeys := by
  change ctx.canonicalFreshKey ∉
    ((Row.underWeight input width).underWorkspace
      (inverseCtx ctx width).canonicalFreshKey .bit
      (inverseCtx ctx width).canonicalFreshKey_fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact Row.row_weight_fresh input

/-- The paid producer changes neither the original coefficient nor the full modulus or caller. -/
lemma produced_read (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState)
    {shape : CShape} (input : CInputRef ctx shape) :
    (produced coefficient modulus environment original).1.1.read (under input width) =
      original.1.read input := by
  unfold produced
  have frame := Native.Shared.One.record_frame
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (ctx := preparedCtx ctx width) (under coefficient width) (under modulus width)
    (statusCell ctx width) (inverseCell ctx width) environment
    (entered original.1 width, original.2) (under input width)
    (status_fresh input) (inverse_fresh input)
  exact frame.trans (entered_read original.1 input)

/-- The full positive-capacity block formula retains every original reference and history. -/
lemma prepared_positive_blocks
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ result, (((positiveProgram layout physical sameWires coefficient modulus).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
            (referenceLift Reference
              (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
        else 0 := by
  dsimp only
  let chosen := positiveActual layout physical sameWires coefficient modulus environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state

/-- Clean receives the exact paid producer Store, Hidden and inverse cell. -/
lemma prepared_positive_operator
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let last := Clean.positiveActual (ctx := preparedCtx ctx (width + 1))
      layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
      (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1)) environment
    let : Fintype chosen.1 := chosen.2.1
    let : Fintype last.1 := last.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      last.2.2.operator (produced coefficient modulus environment original).1 outcome.2 := by
  dsimp only
  intro original outcome
  change _ * (1 : HilbertOperator ctx.register) = _
  exact mul_one _


/-- Releasing the two real private fields restores the complete original caller Store. -/
lemma prepared_positive_store
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 = original.1 := by
  dsimp only
  intro original outcome
  let last := Clean.positiveActual (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
    (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1)) environment
  let : Fintype last.1 := last.2.1
  have restored := Clean.clean_positive_state (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) environment
    (produced coefficient modulus environment original).1 outcome.2
  apply Store.store_eq_of_storage_reads
  intro shape input
  change (Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
    ctx.canonicalFreshKey_fresh
    (Store.popWorkspace (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
      (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh
      (last.2.2.record (produced coefficient modulus environment original).1 outcome.2).1.1)).read
        (.storage input) = _
  rw [Store.read_popWorkspace_underWorkspace, Store.read_popWorkspace_underWorkspace]
  have read := congrArg (fun returned => returned.1.read (under (.storage input) (width + 1)))
    restored
  exact read.trans (produced_read coefficient modulus environment original (.storage input))

/-- The actual returned Hidden is exactly the original producer's returned Hidden. -/
lemma prepared_positive_hidden
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 =
      (produced coefficient modulus environment original).1.2 := by
  dsimp only
  intro original outcome
  exact congrArg Prod.snd (Clean.clean_positive_state (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) environment
    (produced coefficient modulus environment original).1 outcome.2)

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared
