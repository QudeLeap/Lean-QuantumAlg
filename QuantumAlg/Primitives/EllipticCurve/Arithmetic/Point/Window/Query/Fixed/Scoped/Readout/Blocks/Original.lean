/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Original.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Blocks
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Load.Operator
import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Base.Tensor.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Instrument

/-! # Complete scoped query blocks with the original physical Store and Kraus factors -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
open Reset.Storage.ResultFrame (tensor_reference)
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private lemma original_query_lift_unitary {Local Reference : Register}
    (operator : UnitaryOperator Local) :
    Instrument.referenceLift Reference (operator : HilbertOperator Local) =
      (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) :
        HilbertOperator (Local.prod Reference)) :=
  ((unitaryOperator_prodTensor_identity operator).trans
    (tensor_reference (Reference := Reference) (operator : HilbertOperator Local))).symm

private lemma original_query_lift_product {Local Reference : Register}
    (tail : HilbertOperator Local) (body load : UnitaryOperator Local) :
    Instrument.referenceLift Reference
      (tail * (body : HilbertOperator Local) * (load : HilbertOperator Local)) =
    Instrument.referenceLift Reference tail *
      (UnitaryOperator.prodTensor body (1 : UnitaryOperator Reference) :
        HilbertOperator (Local.prod Reference)) *
      (UnitaryOperator.prodTensor load (1 : UnitaryOperator Reference) :
        HilbertOperator (Local.prod Reference)) := by
  simp only [Execution.referenceLift_mul, original_query_lift_unitary]

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment)

private def originalQueryRestoration (store : Store ctx)
    (outcome : Outcome (services := services) parameters) :
    Store ctx × UnitaryOperator ctx.register :=
  let packed := measuredWordFinalStore (oracles := .empty) (services := services)
    parameters.physical parameters.sameWires parameters.frame.result parameters.output
    parameters.mask store outcome
  originalRestorationAtReadout parameters parityRoles environment packed

private def originalQueryOperator (Reference : Register) (store : Store ctx)
    (outcome : Outcome (services := services) parameters) :
    HilbertOperator (ctx.register.prod Reference) :=
  let restored := originalQueryRestoration parameters parityRoles environment store outcome
  let lift (operator : UnitaryOperator ctx.register) :
      HilbertOperator (ctx.register.prod Reference) :=
    UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)
  let reset := measuredWordKraus (oracles := .empty) (services := services) parameters.physical
    parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
    parameters.output parameters.mask store outcome environment.quantum Reference
  lift restored.2 * reset * lift (body.matrix environment.quantum) *
    lift ((parameters.observedLoader store).matrix environment.quantum)

private lemma fixed_query_original_factors (onto : Function.Surjective encoding.encode)
    (Reference : Register) (store : Store ctx)
    (outcome : Outcome (services := services) parameters) :
    let tail := unlookupLaw parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate environment
    (tail.record store (outcome, ())).1 =
      (originalQueryRestoration parameters parityRoles environment store outcome).1 ∧
    Instrument.referenceLift Reference
      (tail.operator store (outcome, ()) *
        (body.matrix environment.quantum : HilbertOperator ctx.register) *
        ((parameters.observedLoader store).matrix environment.quantum :
          HilbertOperator ctx.register)) =
      originalQueryOperator parameters parityRoles body environment Reference store outcome := by
  let tail := unlookupLaw parameters bank wholeBank parityRoles parityDistinct outputDistinct
    outputSeparate environment
  let restored := originalQueryRestoration parameters parityRoles environment store outcome
  let lift (operator : UnitaryOperator ctx.register) :
      HilbertOperator (ctx.register.prod Reference) :=
    UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)
  let bodyMatrix := body.matrix environment.quantum
  let loadMatrix := (parameters.observedLoader store).matrix environment.quantum
  let reset := measuredWordKraus (oracles := .empty) (services := services) parameters.physical
    parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
    parameters.output parameters.mask store outcome environment.quantum Reference
  have same := unlookup_matches_original_readout parameters bank wholeBank parityRoles
    parityDistinct outputDistinct outputSeparate environment onto Reference store outcome
  have restoredLift : Instrument.referenceLift Reference
      (restored.2 : HilbertOperator ctx.register) = lift restored.2 :=
    original_query_lift_unitary restored.2
  have sameTail : Instrument.referenceLift Reference (tail.operator store (outcome, ())) =
      lift restored.2 * reset :=
    same.2.trans (congrArg (fun operator => operator * reset) restoredLift)
  exact ⟨same.1,
    (original_query_lift_product (tail.operator store (outcome, ())) bodyMatrix loadMatrix).trans
      (congrArg (fun operator => operator * lift bodyMatrix * lift loadMatrix) sameTail)⟩

/-- The actual query keeps every record and physical outcome with the original factors. -/
lemma scoped_readout_blocks_original (onto : Function.Surjective encoding.encode)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      Outcome (services := services) parameters))) :
    let actual := scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct outputDistinct outputSeparate body
    (((actual.execute environment Reference state).mapClassical
      (scopedReadoutRecord (services := services) (History := History) parameters bank wholeBank
        parityRoles parityDistinct outputDistinct outputSeparate body)).block result).matrix =
      ∑ entry : Store ctx × (services.HiddenState × History), ∑ outcome,
        let restored := originalQueryRestoration parameters parityRoles environment entry.1 outcome
        if (restored.1, (entry.2.1, (entry.2.2, outcome))) = result then
          let matrix := originalQueryOperator parameters parityRoles body environment
            Reference entry.1 outcome
          matrix * (state.block entry).matrix * matrix.conjTranspose
        else 0 := by
  refine (scoped_readout_blocks (services := services) (History := History) parameters bank
    wholeBank parityRoles parityDistinct outputDistinct outputSeparate body onto environment
    Reference state result).trans ?_
  apply Finset.sum_congr rfl
  intro entry _
  apply Finset.sum_congr rfl
  intro outcome _
  have same := fixed_query_original_factors parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body environment onto Reference entry.1 outcome
  exact congrArg₂ (fun (next : Store ctx)
      (matrix : HilbertOperator (ctx.register.prod Reference)) =>
      if (next, (entry.2.1, (entry.2.2, outcome))) = result then
        matrix * (state.block entry).matrix * matrix.conjTranspose
      else 0) same.1 same.2

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
