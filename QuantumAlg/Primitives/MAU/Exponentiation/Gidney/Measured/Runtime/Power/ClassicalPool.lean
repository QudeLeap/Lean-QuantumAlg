/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Resources
import all
  QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.ClassicalPool

/-! # Paid classical coordinates of the actual repeated squaring and inverse power -/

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

private def preparationClassicalBudget (width index : Nat) :
    ResourcePool (Model oracles services) :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate
    (.wordUnary .copy width))) + index • NativePower.multiplyEnvelope (Model oracles services) width

/-- Positive widths charge the real word copy and each public square before paid inversion. -/
def powerClassicalBudget : Nat → Nat → ResourcePool (Model oracles services)
  | 0, _ => 0
  | width + 1, index => preparationClassicalBudget (width + 1) index +
      Prepared.preparedClassicalBudget (width + 1)

private lemma repeated_classicalLedger (width index : Nat) :
    let trace := NativePower.multiplyEvents (Model oracles services) width
    Reduction.classicalLedger (List.replicate index trace).flatten =
      index • NativePower.multiplyEnvelope (Model oracles services) width := by
  dsimp only
  induction index with
  | zero => rfl
  | succ index earlier =>
      rw [List.replicate_succ, List.flatten_cons, Reduction.classicalLedger_append, earlier,
        succ_nsmul, add_comm (index • _)]
      change ResourcePool.ofList (NativePower.multiplyEvents (Model oracles services) width) +
        _ = _
      simp only [NativePower.multiplyEvents, NativePower.multiplyEnvelope,
        ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero, add_assoc]

private lemma preparation_classicalLedger (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (path : (preparation (oracles := oracles) (services := services)
      base modulus current index).Path) :
    Reduction.classicalLedger ((preparation base modulus current index).eventTrace path) =
      preparationClassicalBudget (oracles := oracles) (services := services) width index := by
  rw [preparation_trace, Reduction.classicalLedger_append, repeated_classicalLedger]
  rfl

private lemma power_positive_classicalLedger_le
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((positiveProgram (oracles := oracles) (services := services) layout physical sameWires
      base modulus index).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      powerClassicalBudget (width + 1) index := by
  dsimp only
  intro original outcome
  rw [positive_trace, Reduction.classicalLedger_append]
  have first := preparation_classicalLedger (oracles := oracles) (services := services)
    (Row.underWeight base (width + 1)) (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index
    (enteredResult (oracles := oracles) (services := services) base modulus index original).2
  have child := Prepared.prepared_positive_classicalLedger_le (ctx := Row.weightCtx ctx (width + 1))
    layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1
      outcome.2
  exact add_le_add first.le child

/-- The actual power dispatcher has the same finite paid coordinates. -/
lemma power_actual_classicalLedger_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires index environment layout base modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((program physical sameWires index layout base modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          powerClassicalBudget width index := by
  cases width with
  | zero => intros; exact le_rfl
  | succ width =>
      exact power_positive_classicalLedger_le layout physical sameWires base modulus index
        environment

end

end QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
