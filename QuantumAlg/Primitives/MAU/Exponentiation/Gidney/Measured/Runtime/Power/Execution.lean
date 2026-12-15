/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Execution

/-! # Actual paid selected-power execution support

Only public widths/positions and physical placement construct code. The original
base and full modulus remain actual reads; unit powers and inverse values are
interpretations of the real returned Store, never constructor promises.
-/

namespace QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
noncomputable section
open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
attribute [local instance] Classical.decEq
variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The actual square writes only its genuine current-word destination. -/
lemma square_read (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) {shape : CShape}
    (other : CInputRef ctx shape) (free : current.key ∉ other.storageKeys)
    (before : Store ctx × services.HiddenState) :
    (squareRecord (oracles := oracles) (services := services) current modulus before).1.1.read
      other = before.1.read other :=
  NativePower.nativePower_scopedMultiply_read_other (model := Model oracles services)
    (NativePower.wordRead current) (NativePower.wordRead current) modulus current other free
      before.1

/-- Actual square freshness preserves every original caller read through all public iterations. -/
lemma loop_read (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat) {shape : CShape}
    (other : CInputRef ctx shape) (free : current.key ∉ other.storageKeys)
    (before : Store ctx × services.HiddenState) :
    (loopRecord (oracles := oracles) (services := services) current modulus count before).1.1.read
      other = before.1.read other := by
  induction count with
  | zero => rfl
  | succ count inductionHypothesis =>
    change (((fun (state : Store ctx × services.HiddenState) => (squareRecord (oracles :=
      oracles) (services := services) current modulus state).1)^[count + 1] before).1.read
      other) = _
    rw [Function.iterate_succ_apply']
    exact (square_read current modulus other free _).trans inductionHypothesis

/-- Actual copying and squaring preserve caller reads outside the one current destination. -/
lemma prefix_read (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (count : Nat) {shape : CShape}
    (other : CInputRef ctx shape) (free : current.key ∉ other.storageKeys)
    (before : Store ctx × services.HiddenState) :
    (prefixRecord (oracles := oracles) (services := services)
      base modulus current count before).1.1.read other = before.1.read other := by
  exact (loop_read current modulus count other free _).trans
    (Store.read_applyOp_of_not_mem_storageKeys before.1 (loadOp base current) other free)

/-- Lexical freshness derives preservation of the original base, modulus and every caller read. -/
lemma enteredResult_read (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (original : Store ctx × services.HiddenState) {shape : CShape} (input : CInputRef ctx shape) :
    (enteredResult (oracles := oracles) (services := services)
      base modulus index original).1.1.read (Row.underWeight input width) =
      original.1.read input := by
  exact (prefix_read (Row.underWeight base width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) index (Row.underWeight input width) (Row.row_weight_fresh input)
    (Row.entered original.1 width, original.2)).trans
      (Store.read_pushWorkspace_underWorkspace original.1 _ _ _ input)

/-- The actual power operator is the original Prepared operator at the true prefix return. -/
lemma power_operator (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    let last := Prepared.positiveActual (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1)) layout physical
      (scope_wires physical sameWires) (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1)) environment
    let : Fintype chosen.1 := chosen.2.1
    let : Fintype last.1 := last.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      last.2.2.operator (enteredResult (oracles := oracles) (services := services) base modulus
        index original).1 outcome.2 := by
  dsimp only
  intro original outcome
  change _ * (1 : HilbertOperator ctx.register) = _
  exact mul_one _

/-- The complete same-program CQ block formula retains arbitrary references and old histories. -/
lemma power_blocks (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ result, (((positiveProgram (oracles := oracles) (services := services) layout physical
      sameWires base modulus index).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
            (referenceLift Reference
              (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
        else 0 := by
  dsimp only
  let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state



/-- Dropping the one real power word restores the complete original caller Store. -/
lemma power_positive_store
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 = original.1 := by
  dsimp only
  intro original outcome
  let last := Prepared.positiveActual (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1)) layout physical
    (scope_wires physical sameWires) (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
  let : Fintype last.1 := last.2.1
  have restored := Prepared.prepared_positive_store (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1))
    layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1
      outcome.2
  apply Store.store_eq_of_storage_reads
  intro shape input
  change (Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
    ctx.canonicalFreshKey_fresh (last.2.2.record
      (enteredResult (oracles := oracles) (services := services) base modulus index original).1
      outcome.2).1.1).read (.storage input) = _
  rw [Store.read_popWorkspace_underWorkspace]
  have read := congrArg (fun returned => returned.read
    (Row.underWeight (.storage input) (width + 1))) restored
  exact read.trans (enteredResult_read base modulus index original (.storage input))

/-- The actual parent Hidden is the exact paid-inverse child's returned Hidden. -/
lemma power_positive_hidden
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 =
      (Prepared.produced (NativePower.wordRead (Row.weightCell ctx (width + 1)))
        (Row.underWeight modulus (width + 1)) environment
        (enteredResult (oracles := oracles) (services := services) base modulus index
      original).1).1.2 := by
  dsimp only
  intro original outcome
  exact Prepared.prepared_positive_hidden (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1))
    layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1
      outcome.2

end
end QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
