/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.ClassicalPool

/-! # Paid classical event coordinates of the real Negative execution -/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- Each paid copy, remainder and subtraction is charged at its actual operand width. -/
def negativePrefixBudget (width : Nat) : ResourcePool
    (Model (oracles := oracles) (services := services)) :=
  ResourcePool.ofCounts
    [(.classicalOperation (BitWord.selectedCoordinate (.wordResize width (width + 1))), 1),
      (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .remainder (width + 1))), 2),
      (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub (width + 1))), 1),
      (.classicalOperation (BitWord.selectedCoordinate (.wordResize (width + 1) width)), 1)]

private lemma negative_prepare_pool (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (prepare (oracles := oracles) (services := services)
      coefficient modulus output).Path) :
    Reduction.classicalLedger ((prepare coefficient modulus output).eventTrace path) =
      negativePrefixBudget width := by
  change ResourcePool.ofList
    [.classicalOperation (BitWord.selectedCoordinate (.wordResize width (width + 1))),
      .classicalOperation (BitWord.selectedCoordinate (.wordBinary .remainder (width + 1))),
      .classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub (width + 1))),
      .classicalOperation (BitWord.selectedCoordinate (.wordBinary .remainder (width + 1))),
      .classicalOperation (BitWord.selectedCoordinate (.wordResize (width + 1) width))] = _
  simp only [negativePrefixBudget, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    ResourcePool.ofCounts_cons, ResourcePool.ofCounts_nil, add_zero]
  rw [show (2 : Nat) = 1 + 1 from rfl]
  simp only [ResourcePool.singleton, Multiset.replicate_add]
  ac_rfl

/-- Zero width is identity and positive width adds the exact five paid operations. -/
def negativeClassicalBudget : Nat → ResourcePool
    (Model (oracles := oracles) (services := services))
  | 0 => 0
  | width + 1 => negativePrefixBudget (width + 1) + (width + 1) • Row.rowClassicalBudget (width + 1)

private lemma negative_positive_classicalLedger_le (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual (width := width) layout physical sameWires
      coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((positiveProgram layout physical sameWires coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          negativePrefixBudget width + width • Row.rowClassicalBudget width := by
  dsimp only
  intro original outcome
  let first := prepareActual (Row.underWeight coefficient width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) environment
  let last := MAC.actual (width := width) (ctx := Row.weightCtx ctx width)
    physical sameWires environment layout (NativePower.wordRead (Row.weightCell ctx width))
    (Row.underWeight modulus width)
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  change Reduction.classicalLedger
    ((prepare (Row.underWeight coefficient width) (Row.underWeight modulus width)
      (Row.weightCell ctx width)).eventTrace
        (first.2.2.record (Row.entered original.1 width, original.2) outcome.1).2 ++
      (MAC.program (ctx := Row.weightCtx ctx width) (width := width) physical sameWires layout
        (NativePower.wordRead (Row.weightCell ctx width))
        (Row.underWeight modulus width)).eventTrace
        (last.2.2.record (prepared coefficient modulus original.1, original.2) outcome.2).2) ≤ _
  rw [Reduction.classicalLedger_append, negative_prepare_pool]
  exact add_le_add le_rfl (MAC.mac_actual_classicalLedger_le (width := width)
    (ctx := Row.weightCtx ctx width) physical sameWires layout
    (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)
    environment _ outcome.2)

/-- Width zero is the genuine identity, while every positive width pays all five prefix writes. -/
lemma negative_actual_classicalLedger_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((program physical sameWires layout coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          negativeClassicalBudget width := by
  cases width with
  | zero => intros; exact le_rfl
  | succ width =>
      exact negative_positive_classicalLedger_le layout physical sameWires coefficient modulus
        environment


end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative
