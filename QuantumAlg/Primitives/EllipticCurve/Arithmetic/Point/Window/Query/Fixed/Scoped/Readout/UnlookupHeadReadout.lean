/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Instrument
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Reference.Factor
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Word

/-! # The fixed unlookup shares the original measured reset Store and operator -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Gate.ClassicalMask
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
open Reset.Storage.ResultFrame (tensor_reference)

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (environment : (Model (services := services)).Environment)

private def fixedUnlookupReadoutHead :=
  let sameTargets := bank.wordTarget_sameTargets parameters.physical wholeBank
    parameters.frame.result parameters.frame.resultDistinct
  (readout parameters outputDistinct outputSeparate).instrument
    (resultTarget parameters bank wholeBank) parameters.physical parameters.sameWires
    parameters.frame.result parameters.frame.resultDistinct sameTargets environment

variable (store : Store ctx) (outcome : Outcome (services := services) parameters)

/-- The fixed reset writes the original measured values and packed mask to the same Store. -/
lemma fixed_unlookup_readout_store :
    let fixed := fixedUnlookupReadoutHead parameters bank wholeBank outputDistinct outputSeparate
      environment
    (fixed.record store outcome).1 =
      measuredWordFinalStore (oracles := .empty) (services := services) parameters.physical
        parameters.sameWires parameters.frame.result parameters.output parameters.mask store
        outcome :=
  rfl

/-- The fixed reset's local matrix lifts to the complete original measured Kraus operator. -/
lemma fixed_unlookup_readout_kraus (Reference : Register) :
    let fixed := fixedUnlookupReadoutHead parameters bank wholeBank outputDistinct outputSeparate
      environment
    Instrument.referenceLift Reference (fixed.operator store outcome) =
      measuredWordKraus (oracles := .empty) (services := services) parameters.physical
        parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
        parameters.output parameters.mask store outcome environment.quantum Reference := by
  let matrix := measuredWordLocalKraus (oracles := .empty) (services := services)
    parameters.physical parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
    parameters.output parameters.mask store outcome environment.quantum
  have original := measuredWordKraus_tensor_reference (oracles := .empty) (services := services)
    parameters.physical parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
    parameters.output parameters.mask store outcome environment.quantum Reference
  exact (original.trans (tensor_reference (Reference := Reference) matrix)).symm

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
