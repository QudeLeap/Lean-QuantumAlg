/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Resources
import all
  QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.ClassicalPool

/-! # Paid classical coordinates in the actual stored Row -/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row

noncomputable section

open Execution ClassicalRoutines ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def preparationClassicalBudget (width : Nat) : ResourcePool
    (Model (oracles := oracles) (services := services)) :=
  ConstantWord.envelope Model width + NativePower.multiplyEnvelope Model width

/-- The actual loader, scoped modular multiplication and capacity reducer all remain charged. -/
def rowClassicalBudget (width : Nat) : ResourcePool
    (Model (oracles := oracles) (services := services)) :=
  preparationClassicalBudget width + Capacity.capacityClassicalBudget width

private lemma row_preparation_classicalLedger_le (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (path : (preparation (oracles := oracles) (services := services)
      selector coefficient modulus weight).Path) :
    Reduction.classicalLedger
      ((preparation selector coefficient modulus weight).eventTrace path) ≤
        preparationClassicalBudget width := by
  let load := ConstantWord.circuit
    (model := Model (oracles := oracles) (services := services)) weight (2 ^ selector.val)
  let multiply := NativePower.scopedMultiply
    (model := Model (oracles := oracles) (services := services))
    coefficient (NativePower.wordRead weight) modulus weight
  have first := ConstantWord.constantWord_pool_le
    (model := Model (oracles := oracles) (services := services)) weight (2 ^ selector.val) path.1
  have second := NativePower.nativePower_scopedMultiply_pool
    (model := Model (oracles := oracles) (services := services))
    coefficient (NativePower.wordRead weight) modulus weight path.2
  change Reduction.classicalLedger (load.eventTrace path.1 ++ multiply.eventTrace path.2) ≤ _
  rw [Reduction.classicalLedger_append]
  exact add_le_add (Reduction.classicalLedger_le_pool _ _ first)
    (Reduction.classicalLedger_le_pool _ _ second.le)

/-- Each actual row preserves the precise resource coordinates of its paid operations. -/
lemma row_actual_classicalLedger_le (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := program layout selector physical sameWires coefficient modulus
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      (code.eventTrace (chosen.2.2.record original outcome).2) ≤ rowClassicalBudget width := by
  dsimp only
  intro original outcome
  let first := preparationStep (oracles := oracles) (services := services) selector
    (underWeight coefficient width) (underWeight modulus width) (weightCell ctx width)
    (entered original.1 width)
  have loaded := row_preparation_classicalLedger_le selector (underWeight coefficient width)
    (underWeight modulus width) (weightCell ctx width) first.2
  let tail := selected layout selector physical sameWires modulus environment
  let : Fintype tail.1 := tail.2.1
  have reduced := Capacity.capacity_actual_classicalLedger_le (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) environment (first.1, original.2) outcome.2
  rw [row_actual_record]
  change Reduction.classicalLedger
    ((preparation selector (underWeight coefficient width) (underWeight modulus width)
      (weightCell ctx width)).eventTrace first.2 ++
      (Capacity.program (ctx := weightCtx ctx width) physical sameWires (frame layout selector)
        (underWeight modulus width) (NativePower.wordRead (weightCell ctx width))).eventTrace
        ((selected layout selector physical sameWires modulus environment).2.2.record
          (first.1, original.2) outcome.2).2) ≤ _
  rw [Reduction.classicalLedger_append]
  exact add_le_add loaded reduced

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row
