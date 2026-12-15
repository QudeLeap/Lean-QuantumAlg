/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Readout
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Correctness
import all QuantumAlg.Algorithms.OrderFinding.General.Recovery.Specification
import all QuantumAlg.Core.Execution.MappedTail
import all QuantumAlg.Core.Algorithm.AlgorithmRun

/-!
# Actual source sampling followed by runtime recovery

The retained recovery record consumes the actual modulus, base and sampled
word in the same store. Its original source result is proved from those reads.
The full run maps the very same source-sample density blocks, retaining their
reference, service state, original history and complete correlated path.
Distribution and success bounds of the complete run remain separate gates.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution ClassicalRoutines.OrderRecovery.Native.Runtime

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- One actual retained option allocation followed by complete runtime recovery. -/
def recoveryStep (t width : Nat) (store : Store (samplingPost t width)) :
    Store (post t width) × (recoveryStage t width).Path :=
  let actual := intoStep (model := Sampling.Native.Framed.model t width)
    (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width)
    (store.pushRetained (resultKey t width) (outputShape t) (resultFresh t width))
  (actual.1, ((), actual.2))

/-- Actual represented modulus/base and measured bits yield the unchanged pure source result. -/
lemma recoveryStep_output_of_bits {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    (store : Store (samplingPost t width))
    (bits : ClassicalAlgorithms.OrderRecovery.TerminalBits t)
    (modulusValue : store.read (samplingInput t width (modulusSourceRef width)) =
      .unsignedWord (modulusSpec hinput access).extendedWord)
    (baseValue : store.read (samplingInput t width (baseSourceRef width)) =
      encodedBase hinput access)
    (measured : store.read (sampleRef t width) = .bits bits) :
    (recoveryStep t width store).1.read (.storage (resultRef t width).toCStorageRef) =
      ClassicalRoutines.OrderRecovery.Native.encodeOutput
        (ClassicalAlgorithms.OrderRecovery.recoverUnitOrder
          (recoverySpec hinput access) (semanticInput hinput access bits)) := by
  exact nativeRecovery_into_result (model := Sampling.Native.Framed.model t width)
    (recoverySpec hinput access) (semanticInput hinput access bits)
    (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width)
    (store.pushRetained (resultKey t width) (outputShape t) (resultFresh t width))
    ((modulusInput_read t width store).trans modulusValue)
    ((baseInput_read t width store).trans baseValue)
    ((sampleInput_read t width store).trans measured)

/-- The real retained recovery tail maps each entire weighted reference-state block. -/
lemma recoveryStage_execute (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (samplingPost t width) Reference
      ((Sampling.Native.Framed.model t width).HiddenState × History)) :
    (recoveryStage t width).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((recoveryStep t width entry.1).1,
          (entry.2.1, (entry.2.2, (recoveryStep t width entry.1).2)))) := by
  simp only [recoveryStage, Circuit.execute_seq, recoveryCode]
  rw [nativeRecovery_into_execute (model := Sampling.Native.Framed.model t width)
    (environment := environment) (modulusInput t width) (baseInput t width)
    (sampleInput t width) (resultRef t width)]
  simp only [Circuit.execute_retain, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

/-- The actual sample record gains its own real recovery path and no replacement input. -/
def recoveredRecord (t width : Nat) (record : (samplingRun t width).Record) :
    (run t width).Record :=
  ((recoveryStep t width record.1).1,
    (record.2.1, (record.2.2.1, (record.2.2.2, (recoveryStep t width record.1).2))))

/-- The complete connected run consumes the very same actual source-sample density blocks. -/
lemma execute_eq_map (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment) (Reference : Register)
    (state : ExecutionState
      (Store (pre width) × (Sampling.Native.Framed.model t width).HiddenState)
      (Register.prod (pre width).register Reference)) :
    (run t width).execute environment Reference state =
      ((samplingRun t width).execute environment Reference state).mapClassical
        (recoveredRecord t width) := by
  refine (Circuit.execute_seq_retained_mapClassical_tail
    (model := Sampling.Native.Framed.model t width)
    (resultKey t width) (outputShape t) (resultFresh t width)
    (samplingCode t width) (recoveryStage t width) environment
    (fun entry =>
      (((recoveryStep t width entry.1).1, entry.2), (recoveryStep t width entry.1).2))
    (recoveryStage_execute t width environment) Reference
    (state.mapClassical (fun store => (store.1, (store.2, store.1))))).trans ?_
  exact congrArg (fun decision : DecidableEq (run t width).Record =>
    @ExecutionState.mapClassical (samplingRun t width).Record (run t width).Record _ _
      (Register.prod (samplingPost t width).register Reference) decision
      ((samplingRun t width).execute environment Reference state) (recoveredRecord t width))
    (Subsingleton.elim _ _)

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
