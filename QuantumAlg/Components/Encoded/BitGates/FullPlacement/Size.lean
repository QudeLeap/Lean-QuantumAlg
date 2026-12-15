/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Count the actual full physical placement wrapper -/

namespace QuantumAlg.EncodedBit.FullPlacement

variable {Source Target : Type} {source : BinaryLabelEncoding Source}
  {target : BinaryLabelEncoding Target}
  {gates : GateModel} {oracles : OracleModel}

/-- Physical placement stores one embedding and retains the complete body. -/
lemma place_size (layout : FullPlacement source target)
    (body : UnitaryCircuit gates oracles (QubitLayout.canonical source.width).toQuantum) :
    (layout.place body).size = 1 + body.size := by
  simp only [place, UnitaryCircuit.unitaryCircuit_placeAt_size]

end QuantumAlg.EncodedBit.FullPlacement
