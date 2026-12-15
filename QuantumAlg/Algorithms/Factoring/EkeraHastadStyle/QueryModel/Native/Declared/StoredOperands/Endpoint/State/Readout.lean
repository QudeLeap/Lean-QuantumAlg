/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.State.Readout

/-! # Read an admitted actual path distribution with its original reference -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def JointEntryLaw {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {shape : CShape}
    (program : AlgorithmRun model pre post shape) (environment : model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (seed : post.register.Index) (value : shape.Value) (probability : ℝ) : Prop :=
  ∀ left right leftRef rightRef,
    ((((program.code.execute environment Reference state).mapClassical
      (fun entry => program.output.eval entry.1)).block value).matrix
      (left, leftRef) (right, rightRef)) =
    if left = seed ∧ right = seed then
      (probability : ℂ) * state.referenceMarginal.matrix leftRef rightRef else 0

private def AdmittedEntryLaw {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {shape : CShape}
    (program : AlgorithmRun model pre post shape) (environment : model.Environment)
    {Reference : Register} (original : OracleInput model.classicalOracles pre Reference)
    (seed : post.register.Index) (value : shape.Value) (probability : ℝ) : Prop :=
  JointEntryLaw program environment
    (original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1))))
    seed value probability

private lemma admitted_readout_of_entries {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {shape : CShape}
    (program : AlgorithmRun model pre post shape) (environment : model.Environment)
    {Reference : Register} (original : OracleInput model.classicalOracles pre Reference)
    (seed : post.register.Index) (value : shape.Value) (probability : ℝ)
    (entries : AdmittedEntryLaw program environment original seed value probability) :
    (StatePromise.mixed
      (BasisReference.target (R := post.register) seed original.caller.state.referenceMarginal)
      (BasisReference.target_normalized (R := post.register) seed
        original.caller.state.referenceMarginal
        ((ExecutionState.referenceMarginal_mass original.caller.state).trans
          original.caller.normalized))).Holds
      (((program.finalState environment Reference original.state).mapClassical
        program.output.eval).block value) := by
  apply AlgorithmRun.basisReference_readout_of_entries program environment original seed value
    probability
  intro left right leftRef rightRef
  exact (entries left right leftRef rightRef).trans
    (congrArg (fun density : DensityOperator Reference =>
      if left = seed ∧ right = seed then
        (probability : ℂ) * density.matrix leftRef rightRef else 0)
      (ExecutionState.mapClassical_referenceMarginal original.state
        (fun entry => (entry.1, (entry.2, entry.1)))))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
