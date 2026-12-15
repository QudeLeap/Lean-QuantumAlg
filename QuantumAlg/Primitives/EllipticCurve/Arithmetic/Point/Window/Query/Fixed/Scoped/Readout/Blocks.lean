/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Load.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Core.Execution.Instrument.Remap

/-! # Complete output blocks of the fixed query at its actual retained measurement -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

/-- Keep the returned Store, service state, incoming history and actual measurement. -/
def scopedReadoutRecord {History : Type}
    (returned : Store ctx × (services.HiddenState × (History ×
      (scopedCircuit (services := services) parameters bank wholeBank parityRoles parityDistinct
        outputDistinct outputSeparate body).Path))) :
    Store ctx × (services.HiddenState × (History × Outcome (services := services) parameters)) :=
  (returned.1, (returned.2.1, (returned.2.2.1,
    scopedMeasurementPath parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body returned.2.2.2)))

/-- The fixed query's actual paid tail gives the returned Store and the local Kraus factor. -/
lemma scoped_readout_blocks (onto : Function.Surjective encoding.encode)
    (environment : (Model (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      Outcome (services := services) parameters))) :
    let actual := scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct outputDistinct outputSeparate body
    let tail := unlookupLaw parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate environment
    (((actual.execute environment Reference state).mapClassical
      (scopedReadoutRecord (services := services) parameters bank wholeBank parityRoles
        parityDistinct outputDistinct outputSeparate body)).block result).matrix =
      ∑ entry : Store ctx × (services.HiddenState × History), ∑ outcome,
        if ((tail.record entry.1 (outcome, ())).1, (entry.2.1, (entry.2.2, outcome))) = result then
          let matrix := Instrument.referenceLift Reference
            (tail.operator entry.1 (outcome, ()) *
              (body.matrix environment.quantum : HilbertOperator ctx.register) *
              ((parameters.observedLoader entry.1).matrix environment.quantum :
                HilbertOperator ctx.register))
          matrix * (state.block entry).matrix * matrix.conjTranspose
        else 0 := by
  let actual := scopedCircuit (services := services) parameters bank wholeBank parityRoles
    parityDistinct outputDistinct outputSeparate body
  let fixed := scopedInstrument parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate onto body environment
  let update := scopedReadoutRecord (services := services) (History := History) parameters bank
    wholeBank parityRoles parityDistinct outputDistinct outputSeparate body
  let branch (entry : Store ctx × (services.HiddenState × History))
      (outcome : Outcome (services := services) parameters) :=
    let matrix := Instrument.referenceLift Reference (fixed.operator entry.1 outcome)
    matrix * (state.block entry).matrix * matrix.conjTranspose
  have projected := Instrument.mapClassical_retained_matrix
    (actual.execute environment Reference state)
    (Instrument.retainedRecord (services := services) fixed.record) branch
    (fixed.blocks Reference state) update result
  refine projected.trans ?_
  apply Finset.sum_congr rfl
  intro entry _
  apply Finset.sum_congr rfl
  intro outcome _
  have label := scopedMeasurementPath_record parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body onto environment entry.1 outcome
  have successor := scoped_readout_store parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body onto environment entry.1 outcome
  have operator := scoped_readout_operator parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body onto environment entry.1 outcome
  simp only [update, scopedReadoutRecord, Instrument.retainedRecord, branch, fixed, label,
    successor, operator]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
