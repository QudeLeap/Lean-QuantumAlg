/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Addition.TTK.Parallel
import all QuantumAlg.Primitives.MAU.Addition.TTK.Resources
import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Stored size of the two actual TTK native words -/

namespace QuantumAlg.MAU.Addition.TTK

open EncodedBit.GateSpec

noncomputable section

private lemma parallelList_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (gates : List (EncodedBit.GateSpec encoding))
    (separate : gates.Pairwise (fun first second =>
      Disjoint (physicalSupport physical first) (physicalSupport physical second))) :
    (parallelProgramList physical oracles gates separate).size = 2 * gates.length + 2 := by
  unfold parallelProgramList
  rw [UnitaryCircuit.nativeLayer_size, List.length_map]

private lemma lowSize (n : Nat) : (parallelLowRippleProgram n).size ≤ 14 * n + 7 := by
  let physical : QubitLayout (encoding n).width := QubitLayout.canonical (encoding n).width
  let first := parallelProgramList physical .empty (preXorGates n)
    (ttk_preXor_independent n physical)
  let middle := programList physical .empty (middleRippleGates n)
  let last := parallelProgramList physical .empty (finalXorGates n)
    (ttk_finalXor_independent n physical)
  have initial : first.size = 2 * (preXorGates n).length + 2 :=
    parallelList_size physical .empty _ _
  have central : middle.size = 2 * (middleRippleGates n).length + 1 :=
    gateSpec_programList_size physical .empty _
  have final : last.size = 2 * (finalXorGates n).length + 2 :=
    parallelList_size physical .empty _ _
  have count : (preXorGates n).length + (middleRippleGates n).length +
      (finalXorGates n).length ≤ 7 * n := by
    have source := low_length n
    simp only [lowRippleGates, List.length_append] at source
    simp only [middleRippleGates, List.length_append]
    omega
  change 1 + first.size + (1 + middle.size + last.size) ≤ _
  rw [initial, central, final]
  omega

private lemma overflowSize (n : Nat) : (overflowProgram n).size ≤ 14 * n + 5 := by
  have size := gateSpec_programList_size (QubitLayout.canonical (overflowEncoding n).width)
    .empty (overflowGates n)
  change (overflowProgram n).size = _ at size
  have source := overflow_length n
  split_ifs at source <;> omega


end

end QuantumAlg.MAU.Addition.TTK
