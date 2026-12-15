/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Execution

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Execution

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Arithmetic
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Accumulate.Arithmetic
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sub.Correctness

/-!
# Actual canonical negative coefficients and coherent MAC action

The native word arithmetic uses the real extended modulus, with both
remainders and a non-underflowing extended subtraction. The returned word
is canonical even at modulus one or full capacity. Its actual MAC action
therefore subtracts the original coefficient times the source modulo N.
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

/-- This word expression follows the actual five native operations in their execution order. -/
def value (coefficient : CShape.Word width) (modulus : CShape.Word (width + 1)) :
    CShape.Word width :=
  CShape.wordResize width (CShape.wordOfNat (width + 1)
    ((CShape.wordSub (width + 1) modulus (CShape.wordOfNat (width + 1)
      ((CShape.wordResize (width + 1) coefficient).toNat % modulus.toNat))).toNat % modulus.toNat))
private lemma negative_load_read (coefficient : CInputRef ctx (.unsignedWord width))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (store.applyOp (load coefficient scratch)).read (NativePower.wordRead scratch) =
      CShape.wordResize (width + 1) (store.read coefficient) :=
  Store.read_applyOp_output store (load coefficient scratch)

private lemma negative_reduce_read (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (store.applyOp (reduce modulus scratch)).read (NativePower.wordRead scratch) =
      CShape.wordOfNat (width + 1) ((store.read (NativePower.wordRead scratch)).toNat %
        (store.read modulus).toNat) := Store.read_applyOp_output store (reduce modulus scratch)

private lemma negative_subtract_read (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (store.applyOp (subtract modulus scratch)).read (NativePower.wordRead scratch) =
      CShape.wordSub (width + 1) (store.read modulus) (store.read (NativePower.wordRead scratch)) :=
  Store.read_applyOp_output store (subtract modulus scratch)

private lemma negative_finish_read (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (store.applyOp (finish scratch output)).read (NativePower.wordRead output) =
      CShape.wordResize width (store.read (NativePower.wordRead scratch)) :=
  Store.read_applyOp_output store (finish scratch output)

private lemma negative_body_value (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (free : scratch.key ∉ modulus.storageKeys)
    (store : Store ctx) :
    (bodyStore coefficient modulus scratch output store).read (NativePower.wordRead output) =
      value (store.read coefficient) (store.read modulus) := by
  have first := Store.read_applyOp_of_not_mem_storageKeys
    store (load coefficient scratch) modulus free
  have second := Store.read_applyOp_of_not_mem_storageKeys
    (store.applyOp (load coefficient scratch)) (reduce modulus scratch) modulus free
  have third := Store.read_applyOp_of_not_mem_storageKeys
    ((store.applyOp (load coefficient scratch)).applyOp (reduce modulus scratch))
    (subtract modulus scratch) modulus free
  rw [bodyStore, negative_finish_read, negative_reduce_read, negative_subtract_read,
    negative_reduce_read, negative_load_read,
    third, second, first]
  rfl


/-- Both real remainders and the extended subtraction compute the canonical negative coefficient. -/
lemma negative_value_nat (coefficient : CShape.Word width) (modulus : CShape.Word (width + 1))
    (positive : 0 < modulus.toNat) (fitted : modulus.toNat ≤ 2 ^ width) :
    (value coefficient modulus).toNat =
      (modulus.toNat - coefficient.toNat % modulus.toNat) % modulus.toNat := by
  have extended : 2 ^ width < 2 ^ (width + 1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos width
    omega
  have resize : (CShape.wordResize (width + 1) coefficient).toNat = coefficient.toNat := by
    exact Nat.mod_eq_of_lt (coefficient.toNat_lt.trans extended)
  have residue : (CShape.wordOfNat (width + 1)
      (coefficient.toNat % modulus.toNat)).toNat = coefficient.toNat % modulus.toNat := by
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ positive).trans_le
      (fitted.trans extended.le))
  have subtractExact := ClassicalRoutines.NumberTheory.NatSub.wordSub_toNat_eq_sub modulus
    (CShape.wordOfNat (width + 1) (coefficient.toNat % modulus.toNat))
      (by rw [residue]; exact (Nat.mod_lt _ positive).le)
  have finalFits : (modulus.toNat - coefficient.toNat % modulus.toNat) % modulus.toNat <
      2 ^ width := (Nat.mod_lt _ positive).trans_le fitted
  unfold value
  rw [resize]
  change ((CShape.wordSub (width + 1) modulus
    (CShape.wordOfNat (width + 1) (coefficient.toNat % modulus.toNat))).toNat % modulus.toNat %
      CShape.wordModulus (width + 1)) % CShape.wordModulus width = _
  rw [subtractExact, residue]
  simp only [CShape.wordModulus, Nat.mod_eq_of_lt (finalFits.trans extended),
    Nat.mod_eq_of_lt finalFits]

/-- The real scratch pop returns the computed word in its actual output cell. -/
lemma negative_prepare_value (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := prepareActual coefficient modulus output environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, ((chosen.2.2.record original outcome).1.1.read
      (NativePower.wordRead output)) = value (original.1.read coefficient) (original.1.read modulus)
        := by
  dsimp only
  intro original outcome
  change (Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
    ctx.canonicalFreshKey_fresh
      (bodyStore (Row.underWeight coefficient (width + 1)) (Row.underWeight modulus (width + 1))
        (Row.weightCell ctx (width + 1))
        (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
          ctx.canonicalFreshKey_fresh)
        (original.1.pushWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
          ctx.canonicalFreshKey_fresh))).read (NativePower.wordRead output) = _
  rw [Store.read_popWorkspace_underWorkspace]
  have result := negative_body_value (Row.underWeight coefficient (width + 1))
    (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1))
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
          ctx.canonicalFreshKey_fresh)
    (Row.row_weight_fresh modulus)
    (original.1.pushWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
          ctx.canonicalFreshKey_fresh)
  have outputRead : NativePower.wordRead
      (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
          ctx.canonicalFreshKey_fresh) =
      (NativePower.wordRead output).underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
        ctx.canonicalFreshKey_fresh := rfl
  rw [outputRead] at result
  simpa only [Row.underWeight, Store.read_pushWorkspace_underWorkspace] using result


/-- The actual coefficient handed to the MAC is the independent canonical negative residue. -/
lemma negative_prepared_value (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    ((prepared coefficient modulus store).read
      (NativePower.wordRead (Row.weightCell ctx width))).toNat =
        ((store.read modulus).toNat - (store.read coefficient).toNat %
          (store.read modulus).toNat) % (store.read modulus).toNat := by
  have result := negative_body_value (Row.underWeight
      (Row.underWeight coefficient width) (width + 1))
    (Row.underWeight (Row.underWeight modulus width) (width + 1))
    (Row.weightCell (Row.weightCtx ctx width) (width + 1))
    ((Row.weightCell ctx width).underWorkspace (Row.weightCtx ctx width).canonicalFreshKey
      (.unsignedWord (width + 1)) (Row.weightCtx ctx width).canonicalFreshKey_fresh)
    (Row.row_weight_fresh (Row.underWeight modulus width))
    (Row.entered (Row.entered store width) (width + 1))
  have preparationValue : (prepared coefficient modulus store).read
      (NativePower.wordRead (Row.weightCell ctx width)) =
        value (store.read coefficient) (store.read modulus) := by
    unfold prepared preparationStore
    rw [Store.read_popWorkspace_underWorkspace]
    have outputRead : NativePower.wordRead
        ((Row.weightCell ctx width).underWorkspace (Row.weightCtx ctx width).canonicalFreshKey
          (.unsignedWord (width + 1)) (Row.weightCtx ctx width).canonicalFreshKey_fresh) =
        (NativePower.wordRead (Row.weightCell ctx width)).underWorkspace
          (Row.weightCtx ctx width).canonicalFreshKey (.unsignedWord (width + 1))
          (Row.weightCtx ctx width).canonicalFreshKey_fresh := rfl
    rw [outputRead] at result
    simpa only [Row.entered, Row.underWeight, Store.read_pushWorkspace_underWorkspace] using result
  rw [preparationValue]
  exact negative_value_nat _ _ positive fitted

/-- Each runtime negative row has exactly the independently defined inverse-MAC weight. -/
lemma negative_stage_weight (modulus coefficient index : Nat) (positive : 0 < modulus) :
    Nat.FixedWidth.ModularAccumulate.stageConstantResidue modulus
      ((modulus - coefficient % modulus) % modulus) index =
        (modulus - Nat.FixedWidth.ModularAccumulate.stageConstantResidue
          modulus coefficient index) % modulus := by
  rw [Measured.Layout.negative_weight modulus coefficient index positive]
  simp only [Nat.FixedWidth.ModularAccumulate.stageConstantResidue, Nat.mod_mul_mod]

/-- The actual prepared Store makes the complete forward label scan the original negative MAC. -/
lemma negative_full_value (layout : Measured.Layout encoding width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (state : Data)
    (ready : MAC.Ready layout (store.read modulus).toNat state) :
    (layout.targetWord (MAC.prefixLabel (oracles := oracles) (services := services)
      layout (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)
      (prepared coefficient modulus store) width le_rfl state)).toNat =
        if layout.control.get state then
          ((layout.targetWord state).toNat +
            (((store.read modulus).toNat - (store.read coefficient).toNat %
              (store.read modulus).toNat) % (store.read modulus).toNat) *
                (layout.sourceWord state).toNat) % (store.read modulus).toNat
        else (layout.targetWord state).toNat := by
  have sameModulus := negative_prepared_read coefficient modulus store modulus
  have result := MAC.mac_prefix_full_value (oracles := oracles) (services := services)
    layout (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)
    (prepared coefficient modulus store) (by rw [sameModulus]; exact positive)
    (by rw [sameModulus]; exact fitted) state (by rw [sameModulus]; exact ready)
  rwa [sameModulus, negative_prepared_value coefficient modulus store positive fitted] at result

/-- The semantic interpretation uses the same actual prepared Store and original coherent frame. -/
def FullAction (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (operator : HilbertOperator ctx.register) : Prop :=
  MAC.FullAction (oracles := oracles) (services := services) (width := width)
    (ctx := Row.weightCtx ctx width) physical sameWires layout
    (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)
    (prepared coefficient modulus store) operator

/-- The positive-capacity wrapper applies the same actual MAC to its returned preparation Store. -/
lemma negative_positive_action (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    let chosen := positiveActual (width := width) layout physical sameWires
      coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      FullAction (oracles := oracles) (services := services) physical sameWires layout
        coefficient modulus store (chosen.2.2.operator (store, hidden) outcome) := by
  dsimp only
  intro hidden outcome
  have sameModulus := negative_prepared_read coefficient modulus store modulus
  let extendedWires : physical.toQuantum.wires =
      (Row.weightCtx ctx width).quantumLayout.wires := by exact sameWires
  have result := MAC.mac_actual_action (width := width)
    (ctx := Row.weightCtx ctx width) physical extendedWires layout
    (NativePower.wordRead (Row.weightCell ctx width))
    (Row.underWeight modulus width) environment (prepared coefficient modulus store)
    (by rw [sameModulus]; exact positive) (by rw [sameModulus]; exact fitted)
    hidden outcome.2
  rw [negative_positive_operator]
  exact result

/-- Every nonzero actual outcome has the same full coherent negative multiply-accumulate action. -/
lemma negative_actual_action (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      FullAction (oracles := oracles) (services := services) physical sameWires layout
        coefficient modulus store (chosen.2.2.operator (store, hidden) outcome) := by
  cases width with
  | zero => intros; exact Or.inr rfl
  | succ width =>
      exact negative_positive_action physical sameWires layout coefficient modulus environment
        store positive fitted

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative
