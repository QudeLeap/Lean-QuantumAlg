/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member.Seed
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Core.Execution.Measurement.Fibers
import all QuantumAlg.Core.Execution.Reference.Observation
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Reference
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing.Parent
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # Original RSA measured children and paid output writes in complete reference entries -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model)
open ShortDLP.CompiledMAU.Recycling.Measured
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N count : Nat)

private abbrev Raw (N : Nat) := (Circuit.ProductTag.Parameter (modulusBits N)).Value

private def originalChild (input : Input N) (raw : Raw N) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  foldMeasured base noQuantum N count input
    (parameterGenerator N raw) (parameterTargetWord N raw)

/-- The original measured arm still acts on every actual raw stored-value fiber. -/
lemma selected_reference_original (input : Input N) (batch : Fin count)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (bank base noQuantum N count) Reference (model.HiddenState × History))
    (weight : Store (bank base noQuantum N count) →
      (bank base noQuantum N count).register.Index → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((selected base noQuantum N count input batch).execute environment Reference state)
      (fun entry basis => weight entry.1 basis) left right =
      ∑ raw : Raw N,
        ExecutionState.referenceFiberSum
          ((originalChild base noQuantum N count input raw).execute environment Reference
            (state.selectClassical (fun entry =>
              entry.1.read (storedParameter base noQuantum N count batch)) raw))
          (fun entry basis => weight entry.1 basis) left right := by
  let parameter := storedParameter base noQuantum N count batch
  let arms := arm base noQuantum N count input
  have selectedLaw := Circuit.ProductFieldCases.reference_fibers parameter arms
    environment Reference state weight left right
  refine selectedLaw.trans ?_
  apply Finset.sum_congr rfl
  intro raw _
  exact congrArg
    (fun child : Circuit model (bank base noQuantum N count) (bank base noQuantum N count) =>
      ExecutionState.referenceFiberSum
        (child.execute environment Reference
          (state.selectClassical (fun entry => entry.1.read parameter) raw))
        (fun entry basis => weight entry.1 basis) left right)
    (arm_eq_original base noQuantum N count input raw)

private def parentProjection (store : Store (bank base noQuantum N count)) :
    Store (frame base N count) :=
  parentStore (frame base N count) (frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) store

private def packedObservation (batch : Fin count) (index : Fin membersPerBatch)
    (weight : Store (frame base N count) → ℂ) (store : Store (bank base noQuantum N count)) : ℂ :=
  let m := shortLogBits N
  let ell := tradeoffBits N
  let readout := resultRead (frame base N count) (frameNoQuantum base noQuantum N count)
    m ell (arithmeticBits N)
  weight ((parentProjection base noQuantum N count store).write
    (Recycling.ClassicalFrame.packedRef base N count batch index)
    (Packing.packedReadoutValue m ell (readout.eval store)))

/-- The real pack and reset implement the original parent observation after each measured arm. -/
lemma member_reference_original (input : Input N) (batch : Fin count) (index : Fin membersPerBatch)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (bank base noQuantum N count) Reference (model.HiddenState × History))
    (weight : Store (frame base N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((code base noQuantum N count input batch index).execute environment Reference state)
      (fun entry _ => weight (parentProjection base noQuantum N count entry.1)) left right =
      ∑ raw : Raw N,
        ExecutionState.referenceFiberSum
          ((originalChild base noQuantum N count input raw).execute environment Reference
            (state.selectClassical (fun entry =>
              entry.1.read (storedParameter base noQuantum N count batch)) raw))
          (fun entry _ => packedObservation base noQuantum N count batch index weight entry.1)
          left right := by
  let observed := fun store => weight (parentProjection base noQuantum N count store)
  let first := selected base noQuantum N count input batch
  let packing := pack base noQuantum N count batch index
  have resetLaw := reference_after_pack base noQuantum N count input batch index
    environment state observed left right
  have packedLaw := Circuit.referenceFiberSum_execute_seq first packing environment
    state observed left right
  have projectedLaw := Packing.measuredPacking_parent_referenceFiberSum (frame base N count)
    (frameNoQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (Recycling.ClassicalFrame.packedRef base N count batch index) environment
    (first.execute environment Reference state) weight left right
  have selectedLaw := selected_reference_original base noQuantum N count input batch
    environment Reference state (fun store _ =>
      packedObservation base noQuantum N count batch index weight store) left right
  exact resetLaw.trans (packedLaw.trans (projectedLaw.trans selectedLaw))

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
