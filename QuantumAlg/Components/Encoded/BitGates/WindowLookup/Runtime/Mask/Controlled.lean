/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Allocated
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Load
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pivot

/-! # Apply the two real layer passes and one control gate to the loaded table row -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def flags (index : Fin width) : CInputRef ctx .bit :=
  .storage (Gate.ClassicalMask.workspaceBit cells index).toCStorageRef

/-- Control X uses the normal edges, and controlled parity phase uses their transposes. -/
def controlled (phase : Bool) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (MaskParallel.allocatedPass placement cells distinct height true phase).seq
    ((MaskPivot.code physical sameWires selector target outside (flags cells) phase).seq
      (MaskParallel.allocatedPass placement cells distinct height false phase))

/-- The original packed table row is read with paid copies before the actual physical selector. -/
def fromRow (source : CInputRef ctx (.unsignedWord width)) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (MaskLoad.code source (Gate.ClassicalMask.workspaceBit cells)).seq
    (controlled physical sameWires placement cells distinct selector target outside height false)

/-- Materializing the real packed source uses only native classical operations. -/
lemma load_zero_quantumTime (source : CInputRef ctx (.unsignedWord width))
    (path : (MaskLoad.code (oracles := oracles) (services := services) source
      (Gate.ClassicalMask.workspaceBit cells)).Path) :
    (MaskLoad.code source (Gate.ClassicalMask.workspaceBit cells)).quantumTime path = 0 :=
  (MaskLoad.copy_resources source (Gate.ClassicalMask.workspaceBit cells) path).2.2

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
