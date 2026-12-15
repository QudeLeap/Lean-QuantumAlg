/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Addition.TTK.Low.Endpoint
public import QuantumAlg.Primitives.MAU.Addition.TTK.Overflow.Endpoint
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Addition.TTK.Low.Endpoint
import all QuantumAlg.Primitives.MAU.Addition.TTK.Low.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Addition.TTK.Overflow.Endpoint
import all QuantumAlg.Primitives.MAU.Addition.TTK.Overflow.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Addition.TTK.NativeSize
import all QuantumAlg.Primitives.MAU.Addition.TTK.Parallel
import all QuantumAlg.Primitives.MAU.Addition.TTK.Resources
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Complete stored size of the two TTK endpoint algorithms -/

namespace QuantumAlg.MAU.Addition.TTK

noncomputable section

/-- Both actual parallel Low layers contribute all their stored native children. -/
public lemma Low.algorithm_codeSize_le (width : Nat) :
    (Low.algorithm width).run.code.size ≤ 14 * width + 9 := by
  have word : (Low.program width).size = 1 + (parallelLowRippleProgram width).size := by
    unfold Low.program
    exact Execution.unitaryOfEqualWires_size _ _ _ _
  have source := lowSize width
  change 1 + (Low.program width).size ≤ _
  omega

/-- The carry output and the complete literal overflow word are included. -/
public lemma Overflow.algorithm_codeSize_le (width : Nat) :
    (Overflow.algorithm width).run.code.size ≤ 14 * width + 7 := by
  have word : (Overflow.program width).size = 1 + (overflowProgram width).size := by
    unfold Overflow.program
    exact Execution.unitaryOfEqualWires_size _ _ _ _
  have source := overflowSize width
  change 1 + (Overflow.program width).size ≤ _
  omega

end

end QuantumAlg.MAU.Addition.TTK
