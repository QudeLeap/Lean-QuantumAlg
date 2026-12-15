/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Input.Copy.Allocated
public import QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
public import QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
public import QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Components.Gates.ClassicalMask.Input.Copy
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-!
# Stored-bit copies followed by a parallel quantum correction

Each structural input bit is copied into its own classical workspace cell.
The correction reads those resulting cells and acts on the supplied physical
target bank. The complete state equation preserves the external reference,
hidden service state, incoming history, both paths and every classical block's
mass. Identity placement retains the same sequential child and storage context.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Copy each input once, then run the correction selected by those copied cells. -/
@[expose] public def paidBody (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  .embed (ContextEmbedding.identity ctx)
    (.seq (copyInputs AlgorithmGate.model oracles services inputs (workspaceBit cells))
      (allocatedCorrection target cells distinct oracles BitWord.model services))

/-- Allocate the copied bits around the same correction on the existing target bank. -/
@[expose] public def paidCode (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  withCellsWithQuantumWires
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx (copyShapes width)
    fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services

open scoped Classical in
/-- The correction operator reads the actual copy output, retaining both execution paths. -/
public lemma paidBody_execute (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (paidBody target cells distinct inputs oracles services).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (allocatedSelectedOperator target cells distinct environment.quantum
          (copyInputsStep AlgorithmGate.model oracles services inputs
            (workspaceBit cells) entry.1).1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let copied := copyInputsStep AlgorithmGate.model oracles services inputs
            (workspaceBit cells) entry.1
          (copied.1, (entry.2.1, (entry.2.2,
            (copied.2, allocatedSelectedPath target cells distinct oracles BitWord.model
              services copied.1)))) := by
  change (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
    (.seq (copyInputs AlgorithmGate.model oracles services inputs (workspaceBit cells))
      (allocatedCorrection target cells distinct oracles BitWord.model services))).execute
        environment Reference state = _
  rw [Circuit.execute_identity_embed, Circuit.execute_seq, maskCopies_execute,
    allocatedCorrection_execute_selected, ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The native event pool is the sum of the copy and correction pools on their actual paths. -/
public lemma paidBody_resourcePool (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (copyInputs AlgorithmGate.model oracles services inputs
      (workspaceBit cells)).Path ×
      (allocatedCorrection target cells distinct oracles BitWord.model services).Path) :
    (paidBody target cells distinct inputs oracles services).resourcePool path =
      (copyInputs AlgorithmGate.model oracles services inputs
        (workspaceBit cells)).resourcePool path.1 +
      (allocatedCorrection target cells distinct oracles BitWord.model services).resourcePool
        path.2 := by
  exact ResourcePool.ofList_append _ _

/-- Embedding keeps the child's depth under every native event-duration interpretation. -/
private lemma embed_depth {model : ExecutionModel}
    {localCtx caller : RuntimeCtx model.kind} {allowAllocation : Bool}
    (placement : ContextEmbedding localCtx caller)
    (body : Circuit model localCtx localCtx false)
    (duration : Resource.Event model → Nat) (path : body.Path) :
    (Circuit.embed (allowAllocation := allowAllocation) placement body).depth duration path =
      body.depth duration path := rfl

/-- Copying precedes correction for every chosen native event-duration interpretation. -/
public lemma paidBody_depth (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services) → Nat)
    (path : (copyInputs AlgorithmGate.model oracles services inputs
      (workspaceBit cells)).Path ×
      (allocatedCorrection target cells distinct oracles BitWord.model services).Path) :
    (paidBody target cells distinct inputs oracles services).depth duration path =
      (copyInputs AlgorithmGate.model oracles services inputs
        (workspaceBit cells)).depth duration path.1 +
      (allocatedCorrection target cells distinct oracles BitWord.model services).depth duration
        path.2 := by
  exact (embed_depth (allowAllocation := true) (ContextEmbedding.identity ctx)
    (.seq (copyInputs AlgorithmGate.model oracles services inputs (workspaceBit cells))
      (allocatedCorrection target cells distinct oracles BitWord.model services))
    duration path).trans (Circuit.depth_seq _ _ duration path.1 path.2)

/-- The copied cells and all other input storage remain resident throughout the body. -/
public lemma paidBody_peakResidentSpace (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidBody target cells distinct inputs oracles services).Path) :
    (paidBody target cells distinct inputs oracles services).peakResidentSpace path =
      ctx.residentSpace :=
  Circuit.peakResidentSpace_embed _ _ path

/-- Auxiliary peak counts the actual input workspace roles without additional body allocation. -/
public lemma paidBody_peakAuxiliarySpace (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidBody target cells distinct inputs oracles services).Path) :
    (paidBody target cells distinct inputs oracles services).peakAuxiliarySpace path =
      ctx.auxiliarySpace :=
  Circuit.peakAuxiliarySpace_embed _ _ path

end

end QuantumAlg.Gate.ClassicalMask
