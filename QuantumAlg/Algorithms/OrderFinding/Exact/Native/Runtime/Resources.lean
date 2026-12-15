/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Execution
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Resources
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Restoration
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Size
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Space
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Time

/-! # Resources and full borrowed restoration of the exact runtime sampler -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime

open Execution
open ShorSourceJoint.SourceRuntimeEndpoint (pre pre_quantumWires)

noncomputable section

/-- The separate resident ledger includes the two borrowed words and the fresh result. -/
def residentBudget (t width : Nat) : SpacePool .quantum :=
  Sampling.Native.Framed.residentBudget (pre width) t width + SpacePool.ofShape (.unsignedWord t)

/-- The auxiliary ledger keeps both original words in their borrowed role. -/
def auxiliaryBudget (t width : Nat) : SpacePool .quantum :=
  Sampling.Native.Framed.auxiliaryBudget (pre width) t width + SpacePool.ofShape (.unsignedWord t)

/-- Count the same sampler syntax, the retained bit decoder, and the outer sequencing node. -/
def codeSize (t : Nat) : Nat := Sampling.Native.Framed.codeSize t + 6 * t + 4

/-- The decoder's two classical arms are counted regardless of the sampled value. -/
lemma runtimeExact_codeSize_le (t width : Nat) : (run t width).code.size ≤ codeSize t := by
  have sampleSize := Sampling.Native.Framed.code_size_le
    (pre width) (pre_quantumWires width) t width
  have decoderSize : (decoder t width).size = 6 * t + 3 := by
    rw [decoder, ClassicalRoutines.TerminalDecode.routine, Circuit.circuit_seq_size,
      Circuit.circuit_retain_size, ClassicalRoutines.TerminalDecode.into_size]
    omega
  change (Circuit.seq (sampleRun t width).code (decoder t width)).size ≤ _
  rw [Circuit.circuit_seq_size, decoderSize]
  change (sampleRun t width).code.size ≤ Sampling.Native.Framed.codeSize t at sampleSize
  unfold codeSize
  omega

/-- Every path charges the same native source events and actual decoder operations. -/
lemma runtimeExact_events_le (t width : Nat) (path : (run t width).code.Path) :
    (run t width).code.resourcePool path ≤ Exact.NativeEndpoint.eventBudget t width := by
  change ResourcePool.ofList ((sampleRun t width).code.eventTrace path.1 ++
    (decoder t width).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  change (sampleRun t width).code.resourcePool path.1 +
    (decoder t width).resourcePool path.2 ≤ _
  rw [show (sampleRun t width).code.resourcePool path.1 =
    Sampling.Native.eventBudget t width from
      Sampling.Native.Framed.code_events (pre width) (pre_quantumWires width) t width path.1]
  exact add_le_add le_rfl
    (ClassicalRoutines.TerminalDecode.terminalDecode_routine_pool_le
      (model := Sampling.Native.Framed.model t width) (samplePost t width) t .bigEndian
      (sampleRef t width) (resultKey t width) (resultFresh t width) path.2)

/-- The exact sampler and decoded suffix fit the original unit-depth formula. -/
lemma runtimeExact_depth_le (t width : Nat) (path : (run t width).code.Path) :
    (run t width).code.depth (fun _ => 1) path ≤ Exact.NativeEndpoint.depthBudget t width := by
  change (sampleRun t width).code.depth (fun _ => 1) path.1 +
    (decoder t width).depth (fun _ => 1) path.2 ≤ _
  rw [show (sampleRun t width).code.depth (fun _ => 1) path.1 =
    Sampling.Native.depthBudget t width from
      Sampling.Native.Framed.code_depth (pre width) (pre_quantumWires width) t width path.1]
  have decoded := ClassicalRoutines.TerminalDecode.terminalDecode_routine_depth_le
    (model := Sampling.Native.Framed.model t width) (samplePost t width) t .bigEndian
    (sampleRef t width) (resultKey t width) (resultFresh t width) (fun _ => 1) path.2
  change (decoder t width).depth (fun _ => 1) path.2 ≤ t * (1 + 1) at decoded
  unfold Exact.NativeEndpoint.depthBudget
  omega

/-- The complete resident space includes the original input and every retained result. -/
lemma runtimeExact_resident_le (t width : Nat) (path : (run t width).code.Path) :
    (run t width).code.peakResidentSpace path ≤ residentBudget t width := by
  change (Circuit.seq (sampleRun t width).code (decoder t width)).Path at path
  change (Circuit.seq (sampleRun t width).code (decoder t width)).peakResidentSpace path ≤ _
  rw [Circuit.peakResidentSpace_seq]
  apply SpacePool.max_le
  · exact (Sampling.Native.Framed.code_residentSpace
      (pre width) (pre_quantumWires width) t width path.1).trans
        (le_add_of_nonneg_right zero_le)
  · refine (ClassicalRoutines.TerminalDecode.terminalDecode_routine_resident_le
      (model := Sampling.Native.Framed.model t width) (samplePost t width) t .bigEndian
      (sampleRef t width) (resultKey t width) (resultFresh t width) path.2).trans_eq ?_
    change ((samplePost t width).addRetained (resultKey t width) (.unsignedWord t)
      (resultFresh t width)).residentSpace = _
    have sample : (samplePost t width).residentSpace =
        Sampling.Native.Framed.residentBudget (pre width) t width :=
      Sampling.Native.Framed.post_residentSpace (pre width) (pre_quantumWires width) t width
    rw [RuntimeCtx.residentSpace_addRetained, sample]
    exact add_comm _ _

/-- Fresh phase systems and decoder storage fit a separate auxiliary budget. -/
lemma runtimeExact_auxiliary_le (t width : Nat) (path : (run t width).code.Path) :
    (run t width).code.peakAuxiliarySpace path ≤ auxiliaryBudget t width := by
  change (Circuit.seq (sampleRun t width).code (decoder t width)).Path at path
  change (Circuit.seq (sampleRun t width).code (decoder t width)).peakAuxiliarySpace path ≤ _
  rw [Circuit.peakAuxiliarySpace_seq]
  apply SpacePool.max_le
  · exact (Sampling.Native.Framed.code_auxiliarySpace
      (pre width) (pre_quantumWires width) t width path.1).trans
        (le_add_of_nonneg_right zero_le)
  · refine (ClassicalRoutines.TerminalDecode.terminalDecode_routine_auxiliary_le
      (model := Sampling.Native.Framed.model t width) (samplePost t width) t .bigEndian
      (sampleRef t width) (resultKey t width) (resultFresh t width) path.2).trans_eq ?_
    change ((samplePost t width).addRetained (resultKey t width) (.unsignedWord t)
      (resultFresh t width)).auxiliarySpace = _
    have sample : (samplePost t width).auxiliarySpace =
        Sampling.Native.Framed.auxiliaryBudget (pre width) t width :=
      Sampling.Native.Framed.post_auxiliarySpace (pre width) (pre_quantumWires width) t width
    rw [RuntimeCtx.auxiliarySpace_addRetained, sample]
    exact add_comm _ _

/-- The full record preserves both borrowed words jointly with every external reference. -/
lemma runtimeExact_borrowedRestored (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (pre width) Reference
      ((Sampling.Native.Framed.model t width).HiddenState × History)) :
    (run t width).code.BorrowedRestored Reference state
      ((run t width).code.execute environment Reference state) := by
  have wires := (pre width).borrowedQuantumWires_sublist
  rw [pre_quantumWires width] at wires
  exact Circuit.borrowedRestored_of_noBorrowedQuantum (run t width).code environment
    (List.sublist_nil.mp wires) Reference state

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime
