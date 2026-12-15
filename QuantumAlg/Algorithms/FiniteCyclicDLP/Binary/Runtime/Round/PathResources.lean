/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.Bounds
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Query
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Support

/-! # Supported paths of the actual complete round use the original native limits -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

private lemma sequence_supported_first {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first second : Circuit model ctx ctx)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (entry : Store ctx × (model.HiddenState × (History × (first.seq second).Path)))
    (live : 0 < (((first.seq second).execute environment Reference state).block entry).mass) :
    ∃ middle : Store ctx × (model.HiddenState × (History × first.Path)),
      middle.2.2.2 = entry.2.2.2.1 ∧
        0 < ((first.execute environment Reference state).block middle).mass := by
  let midway := first.execute environment Reference state
  obtain ⟨last, shaped, reached⟩ :=
    sequentialPrefix_positive first second environment Reference state entry live
  obtain ⟨middle, trace, middleLive⟩ :=
    positiveEarlierHistory second environment Reference midway last reached
  exact ⟨middle, (congrArg Prod.snd trace).trans (congrArg (fun row => row.2.2.2.1) shaped),
    middleLive⟩

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))
    (environment : (geometry.model G).Environment)

/-- A positive actual round's preparation subrecord comes from its original source fiber. -/
lemma round_supported_preparation {N : Nat} (positive : 0 < N)
    (order : CInputRef ctx (.unsignedWord (geometry.orderWidth + 1)))
    (prepared : SupportedPreparationResources environment order positive (Transport.id ctx) prepare)
    (Reference : Register) {H : Type} [Fintype H]
    (state : State ctx Reference ((geometry.model G).HiddenState × H))
    (admitted : ∀ row, 0 < (state.block row).mass → (row.1.read order).toNat = N)
    (row : Store ctx × ((geometry.model G).HiddenState ×
      (H × (roundWithPreparation prepare same qubits readouts scratch).Path)))
    (live : 0 < (((roundWithPreparation prepare same qubits readouts scratch).execute
      environment Reference state).block row).mass) :
    PreparationResources positive prepare row.2.2.2.1.1 := by
  let header := prepare.seq (queryCode (G := G) same)
  let tail := (fourierCode (G := G) same).seq
    ((observeCode (geometry := geometry) (G := G) readouts).seq
      (clearCode (geometry := geometry) (G := G) qubits scratch))
  obtain ⟨queried, queryPath, queryLive⟩ :=
    sequence_supported_first header tail environment Reference state row live
  obtain ⟨ready, prepPath, prepLive⟩ :=
    sequence_supported_first prepare (queryCode (G := G) same) environment Reference state
      queried queryLive
  have readOrder : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read ((Transport.id ctx).liftInput order)).toNat = N := by
    simpa only [Transport.liftInput_id] using admitted
  have exactPath := prepPath.trans (congrArg Prod.fst queryPath)
  exact exactPath ▸ prepared Reference state readOrder ready prepLive

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
