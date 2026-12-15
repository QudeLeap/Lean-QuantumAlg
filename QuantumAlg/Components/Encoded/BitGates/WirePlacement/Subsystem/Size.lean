/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Size
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Count both stored placement nodes of an isolated physical subsystem -/

namespace QuantumAlg.EncodedBit.WireSubsystem

variable {Source Target : Type} {source : BinaryLabelEncoding Source}
  {target : BinaryLabelEncoding Target}
  {gates : GateModel} {oracles : OracleModel}

/-- The complement embedding and complete placement each add one stored node. -/
lemma program_size (placement : WireSubsystem source target)
    (sourceOnto : Function.Surjective source.encode)
    (targetOnto : Function.Surjective target.encode)
    (body : UnitaryCircuit gates oracles (QubitLayout.canonical source.width).toQuantum) :
    (placement.program sourceOnto targetOnto body).size = 2 + body.size := by
  let embedded : UnitaryCircuit gates oracles
      (QubitLayout.canonical placement.paddedEncoding.width).toQuantum :=
    UnitaryCircuit.onBinaryPrefix placement.complementWidth body
  have sourceSize : embedded.size = 1 + body.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size placement.complementWidth body
  calc
    _ = 1 + embedded.size :=
      FullPlacement.place_size (placement.full sourceOnto targetOnto) embedded
    _ = 1 + (1 + body.size) := congrArg (fun size : Nat => 1 + size) sourceSize
    _ = _ := by omega

end QuantumAlg.EncodedBit.WireSubsystem
