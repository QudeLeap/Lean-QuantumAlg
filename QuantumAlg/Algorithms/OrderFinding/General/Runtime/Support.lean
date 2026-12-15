/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Validity
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.BorrowedReadout
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Restoration
import all QuantumAlg.Core.Execution.Borrowed.Support
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Algorithm.AlgorithmRun

/-!
# Original modulus and base in supported actual sample records

One joint borrowed-restoration theorem supplies a supported original store
for each actual sample record. The same original store determines both input
reads, preserving all classical and external-reference correlations.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Every actual supported sample record retains both represented original source inputs. -/
lemma supported_source_reads {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    {Reference : Register}
    (input : Execution.OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference)
    (valid : HasSourceInputs hinput access input.caller.localState)
    (record : (samplingRun t width).Record)
    (supported : record ∈ ((samplingRun t width).executionDistribution
      (Sampling.Native.environment access) input).support) :
    record.1.read (samplingInput t width (modulusSourceRef width)) =
        .unsignedWord (modulusSpec hinput access).extendedWord ∧
      record.1.read (samplingInput t width (baseSourceRef width)) = encodedBase hinput access := by
  have positive := (ExecutionState.mem_support_toPMF_iff
    ((samplingRun t width).execute (Sampling.Native.environment access) Reference input.state)
    ((samplingRun t width).execute_normalized (Sampling.Native.environment access) input)
    record).mp supported
  let initial := input.state.mapClassical (fun value => (value.1, (value.2, value.1)))
  obtain ⟨original, originalPositive, same⟩ :=
    Circuit.borrowedRestored_supported_initial (samplingCode t width) Reference initial
      ((samplingRun t width).execute (Sampling.Native.environment access) Reference input.state)
      (Sampling.Native.Framed.code_borrowedRestored (pre width) (pre_quantumWires width)
        t width (Sampling.Native.environment access) initial) record positive
  obtain ⟨sourceEntry, sourceRecord, sourcePositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff input.state
      (fun value => (value.1, (value.2, value.1))) original).mp originalPositive
  have originalStore : original.1 = sourceEntry.1 :=
    (congrArg Prod.fst sourceRecord).symm
  have callerPositive : 0 < ((input.caller.state).block sourceEntry.1).mass :=
    (ExecutionState.mapClassical_block_mass_pos_iff input.state Prod.fst
      sourceEntry.1).2 ⟨sourceEntry, rfl, sourcePositive⟩
  have reads := source_reads_of_borrowed_eq t width record.1 original.1 same.symm
  rw [originalStore] at reads
  have represented := sourceInputs_read_of_supported hinput access input.caller valid
    sourceEntry.1 callerPositive
  exact ⟨reads.1.trans represented.1, reads.2.trans represented.2⟩

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
