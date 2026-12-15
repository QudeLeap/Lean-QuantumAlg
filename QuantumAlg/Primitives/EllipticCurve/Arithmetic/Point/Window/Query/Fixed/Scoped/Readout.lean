/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument

/-! # The fixed query's retained measurement and its actual Store and Kraus factors -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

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

/-- Read the retained measurement from the real scoped query path. -/
def scopedMeasurementPath
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) : Outcome (services := services) parameters :=
  path.2.2.1.2.1

variable (onto : Function.Surjective encoding.encode)
  (environment : (Model (services := services)).Environment)
  (store : Store ctx) (outcome : Outcome (services := services) parameters)

/-- Each complete scoped record retains its own measured outcome. -/
lemma scopedMeasurementPath_record :
    let fixed := scopedInstrument parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment
    scopedMeasurementPath parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body (fixed.record store outcome).2 = outcome := rfl

/-- The returned Store is the one produced by the actual reset and paid restoration. -/
lemma scoped_readout_store :
    let fixed := scopedInstrument parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment
    let tail := unlookupLaw parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate environment
    (fixed.record store outcome).1 = (tail.record store (outcome, ())).1 := rfl

/-- The paid tail, arithmetic body and actual table load give the local Kraus matrix. -/
lemma scoped_readout_operator :
    let fixed := scopedInstrument parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment
    let tail := unlookupLaw parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate environment
    fixed.operator store outcome =
      tail.operator store (outcome, ()) *
        (body.matrix environment.quantum : HilbertOperator ctx.register) *
        ((parameters.observedLoader store).matrix environment.quantum : HilbertOperator
          ctx.register) := rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
