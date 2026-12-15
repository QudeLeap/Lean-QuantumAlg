/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Record

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Execution

/-!
# Complete negative MAC records and restoration

The five actual native writes change only the owned coefficient and shorter
scratch. The exact returned Store feeds the forward MAC, then both matching
scope pops restore every original caller field and the hidden service state.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- These are the five chronological real native writes, including both remainders. -/
def bodyStore (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) : Store ctx :=
  ((((store.applyOp (load coefficient scratch)).applyOp (reduce modulus scratch)).applyOp
    (subtract modulus scratch)).applyOp (reduce modulus scratch)).applyOp (finish scratch output)

/-- The shorter real scratch is popped from the actual five-write Store. -/
def preparationStore (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) : Store ctx :=
  Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (bodyStore (Row.underWeight coefficient (width + 1)) (Row.underWeight modulus (width + 1))
      (Row.weightCell ctx (width + 1))
      (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
        ctx.canonicalFreshKey_fresh)
      (Row.entered store (width + 1)))

/-- This is the actual Store passed from negative preparation to the forward MAC. -/
def prepared (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    Store (Row.weightCtx ctx width) :=
  preparationStore (Row.underWeight coefficient width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) (Row.entered store width)

/-- Every real write preserves reads structurally separate from its two output cells. -/
lemma negative_body_read_other (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) {shape : CShape}
    (observed : CInputRef ctx shape) (scratchFree : scratch.key ∉ observed.storageKeys)
    (outputFree : output.key ∉ observed.storageKeys) (store : Store ctx) :
    (bodyStore coefficient modulus scratch output store).read observed = store.read observed := by
  unfold bodyStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (finish scratch output) observed outputFree,
    Store.read_applyOp_of_not_mem_storageKeys _ (reduce modulus scratch) observed scratchFree,
    Store.read_applyOp_of_not_mem_storageKeys _ (subtract modulus scratch) observed scratchFree,
    Store.read_applyOp_of_not_mem_storageKeys _ (reduce modulus scratch) observed scratchFree,
    Store.read_applyOp_of_not_mem_storageKeys _ (load coefficient scratch) observed scratchFree]

/-- Freshness of the shorter scratch is derived from the actual lexical allocation. -/
lemma negative_preparation_read_other (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : output.key ∉ observed.storageKeys)
    (store : Store ctx) :
    (preparationStore coefficient modulus output store).read observed = store.read observed := by
  unfold preparationStore
  rw [Store.read_popWorkspace_underWorkspace]
  refine (negative_body_read_other _ _ _ _ (Row.underWeight observed (width + 1))
    (Row.row_weight_fresh observed) ?_ _).trans
      (Store.read_pushWorkspace_underWorkspace store _ _ _ observed)
  change output.key ∉ (Row.underWeight observed (width + 1)).storageKeys
  simpa only [Row.underWeight, CInputRef.storageKeys_underWorkspace] using separate

/-- The returned coefficient Store preserves every transported caller read. -/
lemma negative_prepared_read (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape) :
    (prepared coefficient modulus store).read (Row.underWeight observed width) =
      store.read observed :=
  (negative_preparation_read_other _ _ _ _ (Row.row_weight_fresh observed) _).trans
    (Store.read_pushWorkspace_underWorkspace store _ _ _ observed)

/-- The complete preparation record has exactly the actual native Store and original Hidden. -/
lemma negative_preparation_state (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := prepareActual coefficient modulus output environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 =
      (preparationStore coefficient modulus output original.1, original.2) := by
  intros
  rfl

/-- Five genuine classical instructions have identity Kraus action on the full quantum register. -/
lemma negative_prepare_operator (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := prepareActual coefficient modulus output environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, chosen.2.2.operator original outcome = 1 := by
  dsimp only
  intro original outcome
  change ((((1 : HilbertOperator ctx.register) * 1) * 1) * 1) * 1 = 1
  simp only [mul_one]

/-- The same actual returned Store and outcome select the forward MAC's complete operator. -/
lemma negative_positive_operator (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual (width := width) layout physical sameWires
      coefficient modulus environment
    let last := MAC.actual (width := width) (ctx := Row.weightCtx ctx width)
      physical sameWires environment layout (NativePower.wordRead (Row.weightCell ctx width))
      (Row.underWeight modulus width)
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype last.1 := last.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      last.2.2.operator (prepared coefficient modulus original.1, original.2) outcome.2 := by
  dsimp only
  intro original outcome
  let first := prepareActual (Row.underWeight coefficient width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) environment
  let : Fintype first.1 := first.2.1
  change _ * first.2.2.operator
    (Row.entered original.1 width, original.2) outcome.1 = _
  rw [negative_prepare_operator, mul_one]
  rfl

/-- The measured MAC restores its actual prepared input, and the outer pop removes that word. -/
lemma negative_positive_state (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual (width := width) layout physical sameWires
      coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  dsimp only
  intro original outcome
  let last := MAC.actual (width := width) (ctx := Row.weightCtx ctx width)
    physical sameWires environment layout (NativePower.wordRead (Row.weightCell ctx width))
    (Row.underWeight modulus width)
  let : Fintype last.1 := last.2.1
  have restored := MAC.mac_actual_state (width := width) (ctx := Row.weightCtx ctx width)
    physical sameWires layout (NativePower.wordRead (Row.weightCell ctx width))
    (Row.underWeight modulus width) environment
    (prepared coefficient modulus original.1, original.2) outcome.2
  change (Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
      (last.2.2.record (prepared coefficient modulus original.1, original.2) outcome.2).1.1,
    (last.2.2.record (prepared coefficient modulus original.1, original.2) outcome.2).1.2) = _
  rw [restored]
  apply Prod.ext
  · apply Store.store_eq_of_storage_reads
    intro shape observed
    exact (Store.read_popWorkspace_underWorkspace _ _ _ _ (.storage observed)).trans
      (negative_prepared_read coefficient modulus original.1 (.storage observed))
  · rfl

/-- Every actual negative-MAC outcome restores the entire caller Store and Hidden state. -/
lemma negative_actual_state (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  cases width with
  | zero => intros; rfl
  | succ width =>
      exact negative_positive_state layout physical sameWires coefficient modulus environment

/-- Full correlated execution keeps the same actual Store, Reference, History and paths. -/
lemma negative_actual_blocks (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ result, (((program physical sameWires layout coefficient modulus).execute environment
      Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
          if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
            referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
              (state.block original).matrix *
                (referenceLift Reference
                  (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
          else 0 := by
  dsimp only
  let chosen := actual physical sameWires environment layout coefficient modulus
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative
