/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Support
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources.Support
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.QuantumIO
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.QuantumIO

/-! # The complete fixed query retains its original measurements and prepares no systems -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask
open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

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
  (event : Resource.Event (Model (services := services)))
  (notGate : ∀ coordinate, event ≠ .gate coordinate)
  (notClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)

include notGate notClassical

/-- These counts use the complete real paths, including all paid classical corrections. -/
lemma circuit_nongate_count (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (circuit (services := services) parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).Path) :
    ResourcePool.count event ((circuit parameters bank wholeBank copies copiesDistinct parityRoles
      parityDistinct outputDistinct outputSeparate body).resourcePool path) =
      if (.measurement (2 : ℕ+) : Resource.Event (Model (services := services))) = event then
        wordWidth else 0 := by
  let target := parameters.frame.cycleTarget parameters.lookup
    parameters.outsideAddress parameters.outsideStack
  let placed := resultTarget parameters bank wholeBank
  have loading := FixedLookup.code_count_zero_of_nongate_nonclassical
    parameters.source parameters.lookup target parameters.physical parameters.sameWires placed
    copies copiesDistinct parameters.height event notClassical notGate path.1
  have restoring := FixedUnlookup.restoration_count_zero_of_nongate_nonclassical
    event notGate notClassical parameters.frame parameters.physical parameters.sameWires
    (lowTarget parameters bank wholeBank) (ExistingBits.cells _ parameters.parity parityRoles)
    (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) path.2.2.2
  have reset := ResultFrame.directReset_other_count event notGate notClassical
    (readout parameters outputDistinct outputSeparate) placed parameters.physical
    parameters.sameWires parameters.frame.result parameters.frame.resultDistinct path.2.2.1
  have native := EncodedBit.StoredNative.NonNative.unitary_count_zero
    event notGate notClassical body path.2.1
  unfold circuit unlookup at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq]
  exact (congrArg₂ (· + ·) loading (congrArg₂ (· + ·) native
    (congrArg₂ (· + ·) reset restoring))).trans (by simp)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
