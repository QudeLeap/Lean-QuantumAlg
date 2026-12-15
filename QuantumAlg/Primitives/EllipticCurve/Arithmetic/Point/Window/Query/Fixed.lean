/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.ExistingBits
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Circuit
import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Word
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Frame

/-! # One fixed query on the common retained physical bank -/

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

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model OracleModel.empty BitWord.model services

private def resultTarget : OwnedTarget ctx wordWidth :=
  bank.wordTarget parameters.physical wholeBank parameters.frame.result
    parameters.frame.resultDistinct

private def lowTarget : OwnedTarget ctx (2 ^ lowWidth) :=
  bank.wordTarget parameters.physical wholeBank parameters.frame.lowWord
    parameters.frame.low.targetDistinct

private def readout :
    QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage.ResultFrame
      ctx wordWidth where
  output := parameters.output
  mask := parameters.mask
  outputDistinct := outputDistinct
  outsideMask := outputSeparate

private def load : Circuit (Model (services := services)) ctx ctx false :=
  FixedLookup.code parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    copies copiesDistinct parameters.height

private def restore : Circuit (Model (services := services)) ctx ctx false :=
  let cells := ExistingBits.cells _ parameters.parity parityRoles
  FixedUnlookup.restoration parameters.frame parameters.physical parameters.sameWires
    (lowTarget parameters bank wholeBank) cells
    (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source)

/-- The original retained output bits select native correction with their actual packed Store. -/
def unlookup : Circuit (Model (services := services)) ctx ctx false :=
  ((readout parameters outputDistinct outputSeparate).directReset
    (resultTarget parameters bank wholeBank) parameters.physical parameters.sameWires
    parameters.frame.result parameters.frame.resultDistinct).seq
      (restore parameters bank wholeBank parityRoles parityDistinct)

/-- All six callers may reuse the same real copy cells, while retaining their own selected table. -/
def circuit (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Model (services := services)) ctx ctx false :=
  (load parameters bank wholeBank copies copiesDistinct).seq
    ((Circuit.unitary body).seq
      (unlookup parameters bank wholeBank parityRoles parityDistinct outputDistinct outputSeparate))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
