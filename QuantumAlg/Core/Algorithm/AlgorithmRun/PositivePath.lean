/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Execution.Circuit.Support.Path
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Extract a supported prefix without expanding the joint history at each sequence -/

namespace QuantumAlg

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {allocate : Bool} {Reference : Register}
  {pre mid post : RuntimeCtx model.kind} {History : Type} [Fintype History]
  {environment : model.Environment}

namespace Circuit

/-- A path occurs in some positive final block with its actual incoming state. -/
def PositivePath (code : Circuit model pre post allocate) (environment : model.Environment)
    (state : State pre Reference (model.HiddenState × History)) (path : code.Path) : Prop :=
  ∃ result, 0 < ((code.execute environment Reference state).block result).mass ∧
    result.2.2.2 = path

/-- Projecting the first child preserves the incoming reference and the entire earlier history. -/
lemma PositivePath.first (left : Circuit model pre mid allocate)
    (right : Circuit model mid post allocate)
    {state : State pre Reference (model.HiddenState × History)} {path : (left.seq right).Path}
    (positive : (left.seq right).PositivePath environment state path) :
    left.PositivePath environment state path.1 := by
  obtain ⟨result, mass, rfl⟩ := positive
  exact (seq_path_support environment left right state result mass).1

end Circuit

/-- The path marginal used in a contract supplies a complete positive record of the run. -/
lemma AlgorithmRun.Supports.positivePath {shape : CShape}
    {run : AlgorithmRun model pre post shape allocate}
    {input : ExecutionState (Store pre × model.HiddenState) (Register.prod pre.register Reference)}
    {path : run.code.Path} (supported : run.Supports environment Reference input path) :
    run.code.PositivePath environment
      (input.mapClassical (fun value => (value.1, (value.2, value.1)))) path := by
  obtain ⟨result, same, active⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
    (run.execute environment Reference input) (fun value => value.2.2.2) path).mp supported
  exact ⟨result, active, same⟩

end

end QuantumAlg
