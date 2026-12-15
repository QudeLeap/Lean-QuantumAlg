/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Space
import all QuantumAlg.Primitives.ZReset.Sequence

/-! # Actual readouts and resets reuse the shared runtime bank and its retained cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))

local notation "m" => Geometry.model geometry G

private lemma measurement_same_resident (readouts : List (ZReadout ctx))
    (path : (Circuit.measurementSequence (allowAllocation := true) readouts :
      Circuit m ctx ctx).Path) :
    (Circuit.measurementSequence readouts : Circuit m ctx ctx).peakResidentSpace path ≤
      ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  induction readouts with
  | nil =>
    intro visit present
    exact (List.mem_singleton.mp present) ▸ le_rfl
  | cons head tail ih =>
    intro visit present
    rcases List.mem_append.mp present with headVisit | later
    · exact (List.mem_singleton.mp headVisit) ▸ le_rfl
    · exact ih path.2 visit later

/-- All later operations of a physical round fit the same bound as its paid preparation. -/
lemma round_resident_le (additional : SpacePool .quantum)
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path)
    (prepares : prepare.peakResidentSpace path.1.1 ≤ additional + ctx.residentSpace) :
    (roundWithPreparation prepare same qubits readouts scratch).peakResidentSpace path ≤
      additional + ctx.residentSpace := by
  let query := queryCode (G := G) same
  let fourier := fourierCode (G := G) same
  let measured := observeCode (G := G) (geometry := geometry) readouts
  let reset := clearCode (G := G) (geometry := geometry) qubits scratch
  refine (Circuit.peakResidentSpace_seq (prepare.seq query)
    (fourier.seq (measured.seq reset)) path).le.trans (SpacePool.max_le ?_ ?_)
  · refine (Circuit.peakResidentSpace_seq prepare query path.1).le.trans
      (SpacePool.max_le prepares ?_)
    change SpacePool.max ctx.residentSpace 0 ≤ _
    rw [SpacePool.max_zero]
    exact le_add_self
  · refine (Circuit.peakResidentSpace_seq fourier (measured.seq reset) path.2).le.trans
      (SpacePool.max_le ?_ ?_)
    · change SpacePool.max ctx.residentSpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact le_add_self
    · refine (Circuit.peakResidentSpace_seq measured reset path.2.2).le.trans
        (SpacePool.max_le ?_ ?_)
      · exact (measurement_same_resident readouts path.2.2.1).trans le_add_self
      · exact (ZReset.zReset_sequence_peakResidentSpace (allowAllocation := true)
          (operations := BitWord.model) (resetRealizations geometry qubits)
          (ZReset.Bank.readouts qubits scratch) path.2.2.2).le.trans le_add_self

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
