/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Exact
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.ExistingBits
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Circuit

/-! # The real lookup and unlookup can target one entry of a split physical bank -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width low high : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx width low high)

private structure QueryTargets where
  result : OwnedTarget ctx width
  lowWord : OwnedTarget ctx (2 ^ low)
  result_matches : ∀ index, parameters.physical.toQuantum.wire
      (parameters.frame.result.bit index).wire =
    result.layout.wire (result.position index)
  low_matches : ∀ index, parameters.physical.toQuantum.wire
      (parameters.frame.lowWord.bit index).wire =
    lowWord.layout.wire (lowWord.position index)

variable (targets : QueryTargets parameters)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private def targetedLoad : Circuit (Model (services := services)) ctx ctx :=
  FixedLookup.scopedCode parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup
      parameters.outsideAddress parameters.outsideStack)
    parameters.physical parameters.sameWires targets.result parameters.height

private def targetedRestore : Circuit (Model (services := services)) ctx ctx false :=
  let cells := ExistingBits.cells _ parameters.parity parityRoles
  FixedUnlookup.restoration parameters.frame parameters.physical parameters.sameWires
    targets.lowWord cells
      (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source)

private def targetedReadout : Circuit (Model (services := services)) ctx ctx false :=
  (readout parameters outputDistinct outputSeparate).directReset
    targets.result parameters.physical parameters.sameWires
    parameters.frame.result parameters.frame.resultDistinct

private def targetedScopedCircuit
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Model (services := services)) ctx ctx :=
  (targetedLoad parameters targets).seq
    ((Circuit.embed (ContextEmbedding.identity ctx) (Circuit.unitary body)).seq
      (Circuit.embed (ContextEmbedding.identity ctx)
        ((targetedReadout parameters targets outputDistinct outputSeparate).seq
          (targetedRestore parameters targets parityRoles parityDistinct))))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
