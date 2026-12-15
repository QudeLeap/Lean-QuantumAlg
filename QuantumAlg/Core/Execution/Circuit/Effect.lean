/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Control

import all QuantumAlg.Core.Execution.State.Effect
import all QuantumAlg.Core.Execution.Preparation.Effect
import all QuantumAlg.Core.Execution.Classical.Step.Effect
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Composition.Effect
import all QuantumAlg.Core.Execution.Composition.Parallel
import all QuantumAlg.Core.Execution.Composition.Embedding
import all QuantumAlg.Core.Execution.Interpret.Preserving
import all QuantumAlg.Core.Execution.Context.Layout.View.Effect

/-!
# Certified observations of the actual finite circuit

Backward observations use the same typed instruction syntax, model-owned
probabilities, real Store updates and finite path records as execution.
The persistent service state remains separate from mathematical history.
Every matrix constructed here is a positive contraction on the complete
live register and reference.
These are mathematical observations, not a second execution state or channel.
-/

namespace QuantumAlg

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

namespace Circuit

open Execution

/-- One certified quantum observable for each complete actual classical record. -/
abbrev EffectFamily {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (Reference : Register) (History : Type) :=
  Store ctx × History → Effect (Register.prod ctx.register Reference)

private def conditionalEffectPullback {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Reference : Register} {Hidden LeftPath RightPath : Type}
    (read : Store pre → Bool)
    (first : ∀ {History : Type},
      EffectFamily post Reference (Hidden × (History × LeftPath)) →
        EffectFamily pre Reference (Hidden × History))
    (second : ∀ {History : Type},
      EffectFamily post Reference (Hidden × (History × RightPath)) →
        EffectFamily pre Reference (Hidden × History))
    {History : Type}
    (effects : EffectFamily post Reference (Hidden × (History × (LeftPath ⊕ RightPath)))) :
    EffectFamily pre Reference (Hidden × History) := fun original =>
  match read original.1 with
  | true => first (fun result => effects
      (result.1, (result.2.1, (result.2.2.1, Sum.inl result.2.2.2)))) original
  | false => second (fun result => effects
      (result.1, (result.2.1, (result.2.2.1, Sum.inr result.2.2.2)))) original

private def repeatEffectPullback {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {Hidden Path : Type}
    (body : ∀ {History : Type},
      EffectFamily ctx Reference (Hidden × (History × Path)) →
        EffectFamily ctx Reference (Hidden × History)) :
    (count : Nat) → {History : Type} →
      EffectFamily ctx Reference (Hidden × (History × (Fin count → Path))) →
        EffectFamily ctx Reference (Hidden × History)
  | 0 => fun effects original => effects (original.1, (original.2.1, (original.2.2, Fin.elim0)))
  | count + 1 => fun effects =>
      body (repeatEffectPullback body count (fun result =>
        effects (result.1,
          (result.2.1, (result.2.2.1.1, Fin.cons result.2.2.1.2 result.2.2.2)))))

/-- Pull the final block observables backward through this same finite circuit syntax. -/
def effectPullback {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    (Reference : Register) {History : Type}
    (effects : EffectFamily post Reference (model.HiddenState × (History × code.Path))) :
    EffectFamily pre Reference (model.HiddenState × History) :=
  match code with
  | .id _ => fun original => effects (original.1, (original.2.1, (original.2.2, ())))
  | .classical (model := selected) application => fun original => kernelEffect
      (selected.classicalOperations.evaluate application.token
        (original.1.read application.input))
      (fun result => effects (original.1.write application.output result,
        (original.2.1, (original.2.2, result))))
  | .classicalQuery (model := selected) application => fun original => kernelEffect
      (selected.classicalOracles.transition environment.classical application.query original.2.1
        (original.1.read application.input))
      (fun result => effects (original.1.write application.output result.2,
        (result.1, (original.2.2, result.2))))
  | .unitary program => fun original => Effect.pullbackUnitary
      (UnitaryOperator.prodTensor (program.matrix environment.quantum)
        (1 : UnitaryOperator Reference))
      (effects (original.1, (original.2.1, (original.2.2, ()))))
  | .operandGate application => fun original => Effect.pullbackUnitary
      (UnitaryOperator.prodTensor (application.localOperator original.1)
        (1 : UnitaryOperator Reference))
      (effects (application.record original))
  | .wordQuery application => fun original => Effect.pullbackUnitary
      (UnitaryOperator.prodTensor (application.localOperator environment original.1)
        (1 : UnitaryOperator Reference))
      (effects (application.record original))
  | .measureZ wire output => fun original => ZMeasurement.pullbackEffect
      (fun basis => basis.1 wire) (fun outcome =>
        effects (original.1.write output (.finite outcome),
          (original.2.1, (original.2.2, outcome))))
  | .retain _ctx key shape fresh => fun original =>
      effects (original.1.pushRetained key shape fresh, (original.2.1, (original.2.2, ())))
  | .prepareZero _ctx key layout fresh disjoint => fun original =>
      Effect.compress (basisPreparationEmbedding key layout fresh disjoint
        (BasisPreparation.zero layout))
        (basisPreparationEmbedding_injective key layout fresh disjoint
          (BasisPreparation.zero layout))
        (effects (original.1.pushOwnedLayout key layout fresh disjoint,
          (original.2.1, (original.2.2, ()))))
  | .seq first second =>
      effectPullback first environment Reference
        (effectPullback second environment Reference (fun result =>
        effects (result.1, (result.2.1, (result.2.2.1.1, (result.2.2.1.2, result.2.2.2))))))
  | .ifBit input first second =>
      conditionalEffectPullback (fun store => (store.read input).toBool)
        (effectPullback first environment Reference) (effectPullback second environment Reference)
        effects
  | .ifOutcome input target first second =>
      conditionalEffectPullback (fun store => decide ((store.read input).toFin = target))
        (effectPullback first environment Reference) (effectPullback second environment Reference)
        effects
  | .iterate count body =>
      repeatEffectPullback (effectPullback body environment Reference) count effects
  | .workspace _ctx key shape fresh body => fun original =>
      effectPullback body environment Reference (fun result =>
        effects (Store.popWorkspace key shape fresh result.1, result.2))
          (original.1.pushWorkspace key shape fresh, original.2)
  | .embed placement body =>
      embedEffectPullback placement Reference
        (effectPullback body environment (Register.prod placement.frame.register Reference)) effects
  | .quantumLayoutView view body =>
      view.splitEffectPullback Reference
        (effectPullback body environment Reference (view.joinEffectPullback Reference effects))
  | .parallelClassical join separate first second =>
      parallelEffectPullback join separate Reference
        (effectPullback first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _)
        (effectPullback second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _) effects
  | .parallelQuantum join separate first second =>
      parallelEffectPullback join separate Reference
        (effectPullback first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _)
        (effectPullback second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _) effects
termination_by structural code

end Circuit

namespace Execution.State

/-- Mathematical history reindexing pulls back only the observation's history argument. -/
lemma effectWeight_mapHistory {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (update : H → K)
    (effects : Circuit.EffectFamily ctx Reference K) :
    (state.mapHistory update).effectWeight effects =
      state.effectWeight (fun original => effects (original.1, update original.2)) := by
  unfold mapHistory
  exact ExecutionState.effectWeight_mapClassical_decision _ state _ effects

/-- The actual unitary instruction pulls back the full context-reference observable. -/
lemma effectWeight_unitary {ctx : RuntimeCtx .quantum} {Reference : Register}
    {H : Type} [Fintype H] (state : State ctx Reference H)
    (program : UnitaryOperator ctx.register)
    (effects : Circuit.EffectFamily ctx Reference (H × Unit)) :
    (state.unitary program).effectWeight effects =
      state.effectWeight (fun original => Effect.pullbackUnitary
        (UnitaryOperator.prodTensor program (1 : UnitaryOperator Reference))
        (effects (original.1, (original.2, ())))) := by
  unfold unitary
  rw [ExecutionState.effectWeight_mapClassical_decision,
    ExecutionState.effectWeight_applyUnitary]

/-- Actual random-bit outcomes use the real uniform probability and Store write. -/
lemma effectWeight_randomBits {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H : Type} [Fintype H] (state : State ctx Reference H)
    (width : Nat) (output : CWriteRef ctx (.bits width))
    (effects : Circuit.EffectFamily ctx Reference (H × Fin (2 ^ width))) :
    (state.randomBits width output).effectWeight effects =
      state.effectWeight (fun original => Effect.uniformAverage
        (fun outcome : Fin (2 ^ width) => effects (original.1.write output
          (.bits fun index => outcome.val.testBit (width - 1 - index.val)),
            (original.2, outcome)))) := by
  unfold randomBits
  rw [ExecutionState.effectWeight_mapClassical_decision]
  erw [ExecutionState.effectWeight_uniformChoice]
  rfl

end Execution.State

namespace Circuit

open Execution

private def effectConditionalPart {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden Left Right : Type} [Fintype Hidden] [Fintype Left] [Fintype Right]
    {Reference : Register}
    (first : Preserving Hidden pre post Reference Left)
    (second : Preserving Hidden pre post Reference Right)
    {H : Type} [Fintype H] (choice : Bool) (part : State pre Reference (Hidden × H)) :
    State post Reference (Hidden × (H × (Left ⊕ Right))) :=
  match choice with
  | true => (first part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false => (second part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

private lemma conditionalPreserving_effect_block {kind : ProblemKind}
    {pre post : RuntimeCtx kind} {Hidden Left Right : Type}
    [Fintype Hidden] [Fintype Left] [Fintype Right] {Reference : Register}
    (read : Store pre → Bool)
    (first : Preserving Hidden pre post Reference Left)
    (second : Preserving Hidden pre post Reference Right)
    {H : Type} [Fintype H] (state : State pre Reference (Hidden × H))
    (label : Store post × (Hidden × (H × (Left ⊕ Right)))) :
    ((conditionalPreserving read first second state).val.block label).matrix =
      ∑ choice : Bool,
        ((effectConditionalPart first second choice
          (state.selectClassical (fun record => read record.1) choice)).block label).matrix := rfl

private lemma conditionalPreserving_effect_sum {kind : ProblemKind}
    {pre post : RuntimeCtx kind} {Hidden Left Right : Type}
    [Fintype Hidden] [Fintype Left] [Fintype Right] {Reference : Register}
    (read : Store pre → Bool)
    (first : Preserving Hidden pre post Reference Left)
    (second : Preserving Hidden pre post Reference Right)
    {H : Type} [Fintype H] (state : State pre Reference (Hidden × H))
    (effects : EffectFamily post Reference (Hidden × (H × (Left ⊕ Right)))) :
    (conditionalPreserving read first second state).val.effectWeight effects =
      ∑ choice : Bool,
        (effectConditionalPart first second choice
          (state.selectClassical (fun record => read record.1) choice)).effectWeight effects := by
  simp only [ExecutionState.effectWeight, Effect.weight, conditionalPreserving_effect_block,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]

private lemma effectWeight_interpret_mapPath {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (body : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    (bodyEquation : ∀ {H : Type} [Fintype H]
      (state : State pre Reference (model.HiddenState × H))
      (effects : EffectFamily post Reference (model.HiddenState × (H × body.Path))),
      (body.execute environment Reference state).effectWeight effects =
        state.effectWeight (effectPullback body environment Reference effects))
    {H Result : Type} [Fintype H] [Fintype Result]
    (state : State pre Reference (model.HiddenState × H)) (update : body.Path → Result)
    (effects : EffectFamily post Reference (model.HiddenState × (H × Result))) :
    ((interpret body environment Reference state).val.mapHistory
      (fun history => (history.1, (history.2.1, update history.2.2)))).effectWeight effects =
      state.effectWeight (effectPullback body environment Reference (fun result =>
        effects (result.1, (result.2.1, (result.2.2.1, update result.2.2.2))))) := by
  rw [State.effectWeight_mapHistory]
  change (body.execute environment Reference state).effectWeight (fun result =>
      effects (result.1, (result.2.1, (result.2.2.1, update result.2.2.2)))) = _
  exact bodyEquation state _

/-- The Boolean store partition pulls back through its two complete stored bodies. -/
private lemma effectWeight_conditional {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (read : Store pre → Bool) (first second : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    (firstEquation : ∀ {H : Type} [Fintype H]
      (state : State pre Reference (model.HiddenState × H))
      (effects : EffectFamily post Reference (model.HiddenState × (H × first.Path))),
      (first.execute environment Reference state).effectWeight effects =
        state.effectWeight (effectPullback first environment Reference effects))
    (secondEquation : ∀ {H : Type} [Fintype H]
      (state : State pre Reference (model.HiddenState × H))
      (effects : EffectFamily post Reference (model.HiddenState × (H × second.Path))),
      (second.execute environment Reference state).effectWeight effects =
        state.effectWeight (effectPullback second environment Reference effects))
    {H : Type} [Fintype H] (state : State pre Reference (model.HiddenState × H))
    (effects : EffectFamily post Reference
      (model.HiddenState × (H × (first.Path ⊕ second.Path)))) :
    (conditionalPreserving read (interpret first environment Reference)
      (interpret second environment Reference) state).val.effectWeight effects =
      state.effectWeight (conditionalEffectPullback read
        (effectPullback first environment Reference)
        (effectPullback second environment Reference) effects) := by
  classical
  rw [conditionalPreserving_effect_sum]
  simp only [Fintype.sum_bool, effectConditionalPart]
  rw [effectWeight_interpret_mapPath first environment Reference firstEquation
    (state.selectClassical (fun entry => read entry.1) true)
    (Sum.inl : first.Path → first.Path ⊕ second.Path) effects]
  rw [effectWeight_interpret_mapPath second environment Reference secondEquation
    (state.selectClassical (fun entry => read entry.1) false)
    (Sum.inr : second.Path → first.Path ⊕ second.Path) effects]
  rw [ExecutionState.effectWeight_selectClassical, ExecutionState.effectWeight_selectClassical]
  unfold ExecutionState.effectWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro original _
  cases condition : read original.1 <;>
    simp only [conditionalEffectPullback, condition, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, zero_add, add_zero]

private lemma effectWeight_iterate {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (body : Circuit model ctx ctx allowAllocation) (environment : model.Environment)
    (Reference : Register)
    (bodyEquation : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (model.HiddenState × H))
      (effects : EffectFamily ctx Reference (model.HiddenState × (H × body.Path))),
      (body.execute environment Reference state).effectWeight effects =
        state.effectWeight (effectPullback body environment Reference effects)) :
    ∀ (count : Nat) {H : Type} [Fintype H]
      (state : State ctx Reference (model.HiddenState × H))
      (effects : EffectFamily ctx Reference (model.HiddenState × (H × (Fin count → body.Path)))),
      ((Circuit.iterate count body).execute environment Reference state).effectWeight effects =
        state.effectWeight
          (repeatEffectPullback (effectPullback body environment Reference) count effects) := by
  intro count
  induction count with
  | zero =>
      intro H _ state effects
      rw [execute_iterate_zero, State.effectWeight_mapHistory]
      rfl
  | succ count induction =>
      intro H _ state effects
      rw [execute_iterate_succ, State.effectWeight_mapHistory, induction, bodyEquation]
      rfl

/-- Every final certified block observation has this exact pullback through actual execution.
The statement retains arbitrary initial mixtures and external-reference correlations. -/
lemma effectWeight_execute {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    (Reference : Register) {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H))
    (effects : EffectFamily post Reference (model.HiddenState × (H × code.Path))) :
    (code.execute environment Reference state).effectWeight effects =
      state.effectWeight (effectPullback code environment Reference effects) := by
  induction code generalizing Reference H with
  | id ctx =>
      rw [execute_id, ExecutionState.effectWeight_mapClassical_decision]
      rfl
  | classical application =>
      rw [execute_classical, ExecutionState.effectWeight_mapClassical_decision,
        ExecutionState.effectWeight_kernelChoice]
      rfl
  | classicalQuery application =>
      rw [execute_classicalQuery, effectWeight_queryStep]
      rfl
  | unitary program =>
      rw [execute_unitary, ExecutionState.effectWeight_mapClassical_decision,
        ExecutionState.effectWeight_applyUnitary]
      rfl
  | operandGate application =>
      dsimp only [execute, interpret, GateModel.Operands.execute]
      rw [ExecutionState.effectWeight_mapClassical_decision,
        ExecutionState.effectWeight_applyUnitary]
      rfl
  | wordQuery application =>
      dsimp only [execute, interpret, OracleModel.WordQuery.execute]
      rw [ExecutionState.effectWeight_mapClassical_decision,
        ExecutionState.effectWeight_applyUnitary]
      rfl
  | measureZ wire output =>
      dsimp only [execute, interpret, preserveService]
      rw [State.effectWeight_mapHistory, State.effectWeight_measureZ]
      rfl
  | retain ctx key shape fresh =>
      rw [execute_retain, ExecutionState.effectWeight_mapClassical_decision]
      rfl
  | prepareZero ctx key layout fresh disjoint =>
      dsimp only [execute, interpret, preserveService]
      rw [State.effectWeight_mapHistory, State.effectWeight_prepare]
      rfl
  | seq first second firstEquation secondEquation =>
      rw [execute_seq, State.effectWeight_mapHistory, secondEquation, firstEquation]
      rfl
  | ifBit input first second firstEquation secondEquation =>
      exact effectWeight_conditional (fun store => (store.read input).toBool)
        first second environment Reference
        (firstEquation environment Reference) (secondEquation environment Reference) state effects
  | ifOutcome input target first second firstEquation secondEquation =>
      exact effectWeight_conditional (fun store => decide ((store.read input).toFin = target))
        first second environment Reference
        (firstEquation environment Reference) (secondEquation environment Reference) state effects
  | iterate count body bodyEquation =>
      exact effectWeight_iterate body environment Reference
        (bodyEquation environment Reference) count state effects
  | workspace ctx key shape fresh body bodyEquation =>
      rw [execute_workspace]
      unfold State.popWorkspace
      erw [ExecutionState.effectWeight_mapClassical_decision, bodyEquation]
      unfold State.pushWorkspace
      erw [ExecutionState.effectWeight_mapClassical_decision]
      rfl
  | embed placement body bodyEquation =>
      exact embedPreserving_effect placement Reference
        (fun original => interpret body environment _ original)
        (effectPullback body environment _)
        (fun {_} _ original effects => bodyEquation environment _ original effects)
        state effects
  | quantumLayoutView view body bodyEquation =>
      change (view.join (body.execute environment Reference (view.split state))).effectWeight _ = _
      rw [view.effectWeight_join, bodyEquation, view.effectWeight_split]
      rfl
  | parallelClassical join separate first second firstEquation secondEquation =>
      exact parallelPreserving_effect join separate
        (fun original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (effectPullback first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _)
        (effectPullback second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _)
        (fun {_} _ original effects => firstEquation
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original effects)
        (fun {_} _ original effects => secondEquation
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original effects)
        state effects
  | parallelQuantum join separate first second firstEquation secondEquation =>
      exact parallelPreserving_effect join separate
        (fun original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (effectPullback first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _)
        (effectPullback second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _)
        (fun {_} _ original effects => firstEquation
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original effects)
        (fun {_} _ original effects => secondEquation
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original effects)
        state effects

/-- Partition an actual circuit observation by any finite label on its input
store, service state and earlier history. Each selected execution retains its
original quantum and reference blocks, without normalizing the fiber. -/
lemma effectWeight_execute_partition {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    {Reference : Register} {H D : Type}
    [Fintype H] [Fintype D] [DecidableEq D]
    (state : State pre Reference (model.HiddenState × H))
    (read : Store pre × (model.HiddenState × H) → D)
    (effects : EffectFamily post Reference (model.HiddenState × (H × code.Path))) :
    (code.execute environment Reference state).effectWeight effects =
      ∑ label : D,
        (code.execute environment Reference
          (state.selectClassical read label)).effectWeight effects := by
  simp only [effectWeight_execute]
  have partition := congrArg
    (fun current : State pre Reference (model.HiddenState × H) =>
      current.effectWeight (code.effectPullback environment Reference effects))
    (ExecutionState.finiteSum_selectClassical state read)
  rw [ExecutionState.effectWeight_finiteSum] at partition
  exact partition.symm

end Circuit

end

end QuantumAlg
