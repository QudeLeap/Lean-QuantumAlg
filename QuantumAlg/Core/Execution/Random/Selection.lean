/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Interpret
public import QuantumAlg.Core.Execution.Trace
public import QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Core.Execution.Random.Kernel.Selection
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Execution.Classical.Step
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.State.Density

/-!
# Sampling followed by an actual granted quantum subprogram

The selected native declaration owns its probability distribution. Its actual
finite output is written to the supplied storage reference. An ordered tree
of fixed arms reads that same storage and executes its already-stored native
word over the granted gate and quantum oracle models.

The complete state equality keeps the actual store, persistent service state,
mathematical history, sampled and selected paths, and arbitrary quantum reference.
Every matrix block carries the declaration's actual weight, including zero
probabilities and nonuniform distributions.
-/

namespace QuantumAlg.Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

-- Decidable equality implementations do not change finite block pushforwards.
private lemma mapClassical_instance_eq {C D : Type} [Fintype C] [Fintype D]
    {R : Register} (first second : DecidableEq D) (state : ExecutionState C R) (f : C → D) :
    @ExecutionState.mapClassical C D _ _ R first state f =
      @ExecutionState.mapClassical C D _ _ R second state f := by
  cases Subsingleton.elim first second
  rfl

private lemma mapClassical_function_eq {C D : Type} [Fintype C] [Fintype D]
    {R : Register} {first second : DecidableEq D} (state : ExecutionState C R)
    {f g : C → D} (agree : f = g) :
    @ExecutionState.mapClassical C D _ _ R first state f =
      @ExecutionState.mapClassical C D _ _ R second state g := by
  cases Subsingleton.elim first second
  cases agree
  rfl

private lemma mapClassical_comp_any {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
    {R : Register} {middle : DecidableEq D} {last result : DecidableEq E}
    (state : ExecutionState C R) (first : C → D) (second : D → E) :
    @ExecutionState.mapClassical D E _ _ R last
      (@ExecutionState.mapClassical C D _ _ R middle state first) second =
        @ExecutionState.mapClassical C E _ _ R result state (second ∘ first) := by
  exact (@ExecutionState.executionState_mapClassical_comp C D _ _ R E _ middle last
    state first second).trans (mapClassical_instance_eq last result state _)



variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Reference : Register} {H : Type} [Fintype H]
  (environment : (ExecutionModel.quantum gates oracles operations services).Environment)



-- The native write retains its original result and surrounding service state.


private lemma execute_native (application : operations.Application ctx)
    (state : State ctx Reference (services.HiddenState × H)) :
    (Circuit.classical (allowAllocation := true)
      (model := .quantum gates oracles operations services) application).execute
        environment Reference state =
      (kernelChoice state fun entry => operations.evaluate application.token
        (entry.1.read application.input)).mapClassical (fun entry =>
          (entry.1.1.write application.output entry.2,
            (entry.1.2.1, (entry.1.2.2, entry.2)))) := by
  dsimp only [Circuit.execute, interpret, preserveService, nativeStep, State.mapHistory]
  rw [mapClassical_comp_any (result := inferInstance)]
  exact mapClassical_function_eq _ rfl

/-- The declared finite output shape keeps every original nominal sampling value. -/
@[expose]
public def finiteResultEquiv {shape : CShape} {cardinality : ℕ+}
    (finiteOutput : shape = .finite cardinality) : shape.Value ≃ Fin cardinality := by
  cases finiteOutput
  exact ClassicalRegister.finEquiv cardinality

/-- Shape transport of a structural read keeps the actual same stored value. -/
private lemma finiteResultEquiv_read {shape : CShape} {cardinality : ℕ+}
    (finiteOutput : shape = .finite cardinality) (input : CInputRef ctx shape)
    (store : Store ctx) :
    finiteResultEquiv finiteOutput (store.read input) =
      (store.read (finiteOutput ▸ input)).toFin := by
  cases finiteOutput
  rfl

/-- The finite arm tree reads the native operation's actual result cell. -/
@[expose]
public def finiteSampleInput (application : operations.Application ctx) {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality) :
    CInputRef ctx (.finite cardinality) :=
  finiteOutput ▸ CInputRef.storage application.output.toCStorageRef

/-- Enumerate the native words once, preserving all labels of the declared finite output. -/
@[expose]
public def finiteSampleWords (application : operations.Application ctx) {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout) :
    Fin cardinality → UnitaryCircuit gates oracles ctx.quantumLayout :=
  fun value => words ((finiteResultEquiv finiteOutput).symm value)

/-- The structural finite read selects the word of the same original nominal result. -/
private lemma finiteSampleWords_read (application : operations.Application ctx)
    {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout) (store : Store ctx) :
    finiteSampleWords application finiteOutput words
      (store.read (finiteSampleInput application finiteOutput)).toFin =
        words (store.read (.storage application.output.toCStorageRef)) := by
  dsimp only [finiteSampleWords, finiteSampleInput]
  rw [← finiteResultEquiv_read, Equiv.symm_apply_apply]

/-- Sample a declared finite native result, then select among all pre-stored native words. -/
@[expose, implicit_reducible]
public def sampleUnitary (application : operations.Application ctx) {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout) :
    Circuit (.quantum gates oracles operations services) ctx ctx :=
  .seq (.classical application)
    (Circuit.finiteSelectedUnitary (finiteSampleInput application finiteOutput)
      (finiteSampleWords application finiteOutput words))

/-- Keep the native sample and complete stored-arm path as separate nominal observations. -/
public def sampleUnitaryPath (application : operations.Application ctx) {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout)
    (sample selected : (operations.outputShape application.token).Value) :
    (sampleUnitary (services := services) application finiteOutput words).Path :=
  (sample, Circuit.finiteSelectedPath (allowAllocation := true)
    (operations := operations) (classicalOracles := services)
    (finiteSampleInput application finiteOutput) (finiteSampleWords application finiteOutput words)
    (finiteResultEquiv finiteOutput selected))

open scoped Classical in
/-- Exact native sampling, writes, selected words, complete histories and reference blocks. -/
public lemma sampleUnitary_execute (application : operations.Application ctx) {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout)
    (state : State ctx Reference (services.HiddenState × H)) :
    (sampleUnitary (services := services) application finiteOutput words).execute
      environment Reference state =
      ((kernelChoice state fun entry => operations.evaluate application.token
        (entry.1.read application.input)).applyUnitary fun entry =>
          UnitaryOperator.prodTensor ((words entry.2).matrix environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical
            (fun entry => (entry.1.1.write application.output entry.2,
              (entry.1.2.1, (entry.1.2.2,
                sampleUnitaryPath application finiteOutput words entry.2 entry.2)))) := by
  change (((Circuit.finiteSelectedUnitary (allowAllocation := true)
      (operations := operations) (classicalOracles := services)
      (finiteSampleInput application finiteOutput)
      (finiteSampleWords application finiteOutput words)).execute
        environment Reference ((Circuit.classical (allowAllocation := true)
          (model := .quantum gates oracles operations services)
          application).execute environment Reference state)).mapHistory fun history =>
            (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) = _
  rw [Circuit.finiteSelectedUnitary_execute, execute_native]
  simp only [finiteSampleWords_read]
  rw [ExecutionState.applyUnitary_mapClassical]
  dsimp only [State.mapHistory]
  rw [mapClassical_comp_any (result := inferInstance),
    mapClassical_comp_any (result := inferInstance)]
  simp only [Function.comp_def, finiteSampleInput, ← finiteResultEquiv_read,
    Store.read_write_same, sampleUnitaryPath]
  exact mapClassical_function_eq _ rfl

/-- Sampling is charged before exactly the selected native word, even on zero-weight labels. -/
public lemma sampleUnitary_eventTrace (application : operations.Application ctx)
    {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout)
    (sample selected : (operations.outputShape application.token).Value) :
    (sampleUnitary (services := services) application finiteOutput words).eventTrace
      (sampleUnitaryPath application finiteOutput words sample selected) =
        [.classicalOperation (operations.coordinate application.token)] ++
          (words selected).eventTrace operations services := by
  change [.classicalOperation (operations.coordinate application.token)] ++
    (Circuit.finiteSelectedUnitary (allowAllocation := true)
      (operations := operations) (classicalOracles := services)
      (finiteSampleInput application finiteOutput)
      (finiteSampleWords application finiteOutput words)).eventTrace _ = _
  rw [Circuit.finiteSelectedUnitary_eventTrace]
  simp only [sampleUnitaryPath, Circuit.finiteSelectedValue_path,
    finiteSampleWords, Equiv.symm_apply_apply]

open scoped Classical in
/-- Each actual final record contains precisely the corresponding weighted input blocks. -/
public lemma sampleUnitary_block_matrix (application : operations.Application ctx)
    {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout)
    (state : State ctx Reference (services.HiddenState × H))
    (result : Store ctx × (services.HiddenState ×
      (H × (sampleUnitary (services := services) application finiteOutput words).Path))) :
    (((sampleUnitary (services := services) application finiteOutput words).execute
      environment Reference state).block
      result).matrix =
      ∑ entry : Store ctx × (services.HiddenState × H),
        ∑ outcome : (operations.outputShape application.token).Value,
          if (entry.1.write application.output outcome,
              (entry.2.1, (entry.2.2,
                sampleUnitaryPath application finiteOutput words outcome outcome))) = result then
            (operations.evaluate application.token
              (entry.1.read application.input) outcome).toReal •
              (let operator := UnitaryOperator.prodTensor
                ((words outcome).matrix environment.quantum)
                (1 : UnitaryOperator Reference)
               (operator : HilbertOperator (ctx.register.prod Reference)) *
                 (state.block entry).matrix *
                   (operator : HilbertOperator (ctx.register.prod Reference)).conjTranspose)
          else 0 := by
  rw [sampleUnitary_execute]
  simp only [ExecutionState.mapClassical]
  rw [Fintype.sum_prod_type]
  simp only [kernelChoice_selected_block_matrix]

private lemma mapClassical_marginal {C D : Type} [Fintype C] [Fintype D]
    {R : Register} {decision : DecidableEq D} (state : ExecutionState C R) (f : C → D) :
    (@ExecutionState.mapClassical C D _ _ R decision state f).quantumMarginal =
      state.quantumMarginal :=
  @ExecutionState.mapClassical_quantumMarginal C D _ _ R decision state f

/-- The quantum/reference marginal is the complete weighted mixture of the executed words. -/
public lemma sampleUnitary_quantumMarginal_matrix (application : operations.Application ctx)
    {cardinality : ℕ+}
    (finiteOutput : operations.outputShape application.token = .finite cardinality)
    (words : (operations.outputShape application.token).Value →
      UnitaryCircuit gates oracles ctx.quantumLayout)
    (state : State ctx Reference (services.HiddenState × H)) :
    ((sampleUnitary (services := services) application finiteOutput words).execute
      environment Reference state).quantumMarginal.matrix =
      ∑ entry : Store ctx × (services.HiddenState × H),
        ∑ outcome : (operations.outputShape application.token).Value,
          (operations.evaluate application.token
              (entry.1.read application.input) outcome).toReal •
            (let operator := UnitaryOperator.prodTensor ((words outcome).matrix environment.quantum)
              (1 : UnitaryOperator Reference)
             (operator : HilbertOperator (ctx.register.prod Reference)) *
               (state.block entry).matrix *
                 (operator : HilbertOperator (ctx.register.prod Reference)).conjTranspose) := by
  rw [sampleUnitary_execute, mapClassical_marginal,
    kernelChoice_selected_mixture_matrix]


end

end QuantumAlg.Execution
