/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Size

/-! # Static sizes of actual parallel encoded gate lists -/

namespace QuantumAlg.EncodedBit.GateSpec

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Actual parallel scheduling adds one outer placement to the serial list's node count. -/
lemma parallelProgramList_size_eventCard (physical : QubitLayout encoding.width)
    (oracles : OracleModel) (gates : List (GateSpec encoding))
    (separate : gates.Pairwise (fun first second =>
      Disjoint (physicalSupport physical first) (physicalSupport physical second))) :
    (parallelProgramList physical oracles gates separate).size =
      2 * (parallelProgramList physical oracles gates separate).eventCost.card + 2 := by
  rw [parallelProgramList_eventCost, programList_eventCost_card, parallelProgramList,
    UnitaryCircuit.nativeLayer_size, List.length_map]

end QuantumAlg.EncodedBit.GateSpec
