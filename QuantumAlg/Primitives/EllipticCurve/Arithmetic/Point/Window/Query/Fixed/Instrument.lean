/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Instrument
import all QuantumAlg.Core.Execution.Instrument.Comparison

/-! # Record the common fixed query with precisely its original retained measurements -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (copies : Cells ctx (copyShapes wordWidth)) (copiesDistinct : copies.Distinct)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private abbrev Outcome :=
  (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts parameters.physical parameters.sameWires parameters.frame.result
      parameters.output)).Path

private def loadLaw (environment : (Model (services := services)).Environment) :
    Instrument (load parameters bank wholeBank copies copiesDistinct) Unit environment :=
  let args := parameters
  let target := args.frame.cycleTarget args.lookup args.outsideAddress args.outsideStack
  let placed := resultTarget parameters bank wholeBank
  Instrument.ofUnitaryRecord _ environment
    (FixedLookup.record args.source args.lookup target args.physical args.sameWires
      placed copies copiesDistinct args.height)
    (FixedLookup.operator args.source args.lookup target args.physical args.sameWires
      placed copies copiesDistinct args.height environment.quantum)
    (FixedLookup.execute_record args.source args.lookup target args.physical args.sameWires
      placed copies copiesDistinct args.height environment)

private def unlookupLaw (environment : (Model (services := services)).Environment) :
    Instrument (unlookup parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate)
      (Outcome (services := services) parameters × Unit) environment :=
  let args := parameters
  let sameTargets := bank.wordTarget_sameTargets args.physical wholeBank args.frame.result
    args.frame.resultDistinct
  let reset := (readout parameters outputDistinct outputSeparate).instrument
    (resultTarget parameters bank wholeBank) args.physical args.sameWires
    args.frame.result args.frame.resultDistinct sameTargets environment
  let restore := FixedUnlookup.instrument args.frame args.physical args.sameWires
    (lowTarget parameters bank wholeBank)
    (ExistingBits.cells _ args.parity parityRoles)
    (ExistingBits.cells_distinct _ args.parity parityRoles parityDistinct)
    (.storage args.mask.toCStorageRef) args.temporary (RuntimeTable.splitInputs args.source)
      environment
  reset.seq restore

private def withUnitOutcomes {Measurement : Type} :
    Measurement ≃ Unit × (Unit × (Measurement × Unit)) where
  toFun measurement := ((), (), measurement, ())
  invFun actual := actual.2.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟩, ⟨⟩, measurement, ⟨⟩⟩
    rfl

/-- The real table copies add no outcomes, and every original retained measurement is present. -/
def instrument (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Model (services := services)).Environment) :
    Instrument (circuit parameters bank wholeBank copies copiesDistinct parityRoles parityDistinct
      outputDistinct outputSeparate body) (Outcome (services := services) parameters) environment :=
  let loaded := loadLaw parameters bank wholeBank copies copiesDistinct environment
  let native := Instrument.ofUnitaryRecord (Circuit.unitary (allowAllocation := false) body)
    environment (fun store => (store, MaskPair.unitPath body))
      (fun _ => body.matrix environment.quantum)
    (MaskPair.unitary_execute environment body)
  let restored := unlookupLaw parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate environment
  (loaded.seq (native.seq restored)).onOutcomes withUnitOutcomes

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
