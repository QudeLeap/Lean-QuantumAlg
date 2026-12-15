/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Record
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Complete actual row blocks and caller storage restoration

The only caller-visible classical change occurs in the fresh weight scope.
The measured row restores its input Store, then the literal outer pop removes
that weight. Every original structural read, hidden service state, incoming
History and external Reference remains in the same actual block equation.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row

noncomputable section

open Execution Execution.Instrument ClassicalRoutines ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The actual outer allocation supplies the sole weight word beside the original caller Store. -/
def entered (store : Store ctx) (width : Nat) : Store (weightCtx ctx width) :=
  store.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh

/-- The returned paid loader and multiplier Store is the measured row's actual input. -/
def prepared (selector : Fin width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    Store (weightCtx ctx width) :=
  (preparationStep (oracles := oracles) (services := services) selector
    (underWeight coefficient width) (underWeight modulus width) (weightCell ctx width)
    (entered store width)).1

/-- This is exactly the child Capacity certificate read by the actual sequential row. -/
def selected (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed
      (Capacity.program (ctx := weightCtx ctx width) physical sameWires (frame layout selector)
        (underWeight modulus width) (NativePower.wordRead (weightCell ctx width))) environment :=
  Capacity.actual (ctx := weightCtx ctx width) physical sameWires environment
    (frame layout selector) (underWeight modulus width)
      (NativePower.wordRead (weightCell ctx width))

/-- Loading and aliasing the weight output preserve every structurally separate actual read. -/
lemma row_preparation_read (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width)) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : weight.key ∉ observed.storageKeys)
    (store : Store ctx) :
    (preparationStep (oracles := oracles) (services := services)
      selector coefficient modulus weight store).1.read observed = store.read observed := by
  exact (NativePower.nativePower_scopedMultiply_read_other
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    coefficient (NativePower.wordRead weight) modulus weight observed separate _).trans
      (ConstantWord.constantWord_fold_read_other
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        weight _ observed separate store)

/-- Real lexical freshness separates the weight cell from every transported caller reference. -/
lemma row_weight_fresh {shape : CShape} (observed : CInputRef ctx shape) :
    (weightCell ctx width).key ∉ (underWeight observed width).storageKeys := by
  change ctx.canonicalFreshKey ∉
    (observed.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => ctx.canonicalFreshKey_fresh
    (observed.storageKeys_subset_context present)

/-- The actual prepared weight Store retains every original operand and caller field. -/
lemma row_prepared_read (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape) :
    (prepared (oracles := oracles) (services := services)
      selector coefficient modulus store).read (underWeight observed width) =
        store.read observed := by
  exact (row_preparation_read selector (underWeight coefficient width)
    (underWeight modulus width) (weightCell ctx width) (underWeight observed width)
    (row_weight_fresh observed) (entered store width)).trans
      (Store.read_pushWorkspace_underWorkspace store _ _ _ observed)

/-- The same outcome retains the real preparation path and Capacity path in chronological order. -/
lemma row_actual_record (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    let tail := selected layout selector physical sameWires modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype tail.1 := tail.2.1
    ∀ original outcome, chosen.2.2.record original outcome =
      let first := preparationStep (oracles := oracles) (services := services) selector
        (underWeight coefficient width) (underWeight modulus width) (weightCell ctx width)
        (entered original.1 width)
      let final := tail.2.2.record (first.1, original.2) outcome.2
      ((Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width)
          ctx.canonicalFreshKey_fresh final.1.1, final.1.2), (first.2, final.2)) := by
  intros
  rfl

/-- The real classical preparation contributes identity; the same Capacity row is the operator. -/
lemma row_actual_operator (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    let tail := selected layout selector physical sameWires modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype tail.1 := tail.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      tail.2.2.operator
        (prepared (oracles := oracles) (services := services)
          selector coefficient modulus original.1, original.2) outcome.2 := by
  intros
  exact mul_one _

/-- The actual measured row and matching weight release restore the entire caller Store. -/
lemma row_actual_store (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 = original.1 := by
  dsimp only
  intro original outcome
  rw [row_actual_record]
  dsimp only
  have restored := Capacity.capacity_actual_store (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) environment
    (prepared (oracles := oracles) (services := services)
      selector coefficient modulus original.1, original.2) outcome.2
  refine (congrArg (Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh) restored).trans ?_
  apply Store.store_eq_of_storage_reads
  intro shape observed
  exact (Store.read_popWorkspace_underWorkspace _ _ _ _ (.storage observed)).trans
    (row_prepared_read selector coefficient modulus original.1 (.storage observed))

/-- No paid classical operation or measured row changes the original hidden service state. -/
lemma row_actual_hidden (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2 := by
  dsimp only
  intro original outcome
  rw [row_actual_record]
  exact Capacity.capacity_actual_hidden (ctx := weightCtx ctx width) physical sameWires
    (frame layout selector) (underWeight modulus width)
      (NativePower.wordRead (weightCell ctx width))
    environment _ outcome.2

/-- Complete arbitrary correlated blocks retain this exact real record and the same Reference. -/
lemma row_actual_blocks (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ result,
      (((program layout selector physical sameWires coefficient modulus).execute environment
        Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
          if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
            referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
              (state.block original).matrix *
                (referenceLift Reference
                  (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
          else 0 := by
  dsimp only
  let chosen := actual layout selector physical sameWires coefficient modulus environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row
