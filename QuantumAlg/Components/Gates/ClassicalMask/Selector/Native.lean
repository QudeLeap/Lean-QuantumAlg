/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Selector
public import QuantumAlg.Core.Execution.Circuit.Size
public import QuantumAlg.Core.Execution.Time
public import QuantumAlg.Core.Execution.State
public import QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Components.Gates.ClassicalMask.Selector
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Selected.Bit
import all QuantumAlg.Core.Execution.Selected.Conditional
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Fixed native single-qubit feedback on actual stored cells

The source operator is fixed before execution. A Boolean or finite-two cell
selects that operator or identity on its original wire. The complete selected
path, unchanged Store, persistent hidden state, history and arbitrary reference
are retained, including phase and subnormalized quantum blocks.
-/

namespace QuantumAlg.Gate.ClassicalMask.Selector

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The actual sum path selects the same fixed arm and retains its complete unitary subpath. -/
public def nativeSelectedPath {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (operator : UnitaryOperator (Qubits 1))
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (store : Store ctx) :
    (selector.nativeCode operator wire qubit oracles operations services).Path :=
  match selector with
  | .bit input => if (store.read input).toBool then Sum.inl () else Sum.inr ()
  | .outcome input =>
      if decide ((store.read input).toFin = 1) then Sum.inl () else Sum.inr ()

/-- The chosen unitary arm contributes one single-qubit event or no native gate. -/
public def nativeCount {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (operator : UnitaryOperator (Qubits 1))
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (selector.nativeCode operator wire qubit oracles operations services).Path → Nat :=
  match selector with
  | .bit _ => fun path => by
      change Unit ⊕ Unit at path
      exact match path with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
  | .outcome _ => fun path => by
      change Unit ⊕ Unit at path
      exact match path with
      | Sum.inl _ => 1
      | Sum.inr _ => 0

variable {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
  (operator : UnitaryOperator (Qubits 1))
  (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
  (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)

/-- Each actual path selects at most one native single-qubit event. -/
public lemma nativeCount_le_one
    (path : (selector.nativeCode operator wire qubit oracles operations services).Path) :
    selector.nativeCount operator wire qubit oracles operations services path ≤ 1 := by
  cases selector with
  | bit input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1
  | outcome input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1

/-- The actual trace contains precisely the selected native gate and no classical copy. -/
public lemma native_eventTrace
    (path : (selector.nativeCode operator wire qubit oracles operations services).Path) :
    (selector.nativeCode operator wire qubit oracles operations services).eventTrace path =
      List.replicate (selector.nativeCount operator wire qubit oracles operations services path)
        (Resource.Event.gate
          (model := .quantum AlgorithmGate.model oracles operations services) .singleQubit) := by
  cases selector with
  | bit input => cases path <;> rfl
  | outcome input => cases path <;> rfl

/-- The existing native branch takes at most one quantum layer. -/
public lemma native_quantumTime_le_one
    (path : (selector.nativeCode operator wire qubit oracles operations services).Path) :
    (selector.nativeCode operator wire qubit oracles operations services).quantumTime path ≤ 1 := by
  cases selector with
  | bit input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1
  | outcome input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1

/-- Both arms remain in the original live context without allocating additional storage. -/
public lemma native_visitedContexts
    (path : (selector.nativeCode operator wire qubit oracles operations services).Path) :
    (selector.nativeCode operator wire qubit oracles operations services).visitedContexts path =
      [ctx] := by
  cases selector with
  | bit input => cases path <;> rfl
  | outcome input => cases path <;> rfl

/-- Both fixed native arms count regardless of the actual classical value. -/
public lemma native_size :
    (selector.nativeCode operator wire qubit oracles operations services).size = 5 := by
  cases selector <;> rfl

private lemma nativeCode_X_eq :
    selector.nativeCode Gate.XOp wire qubit oracles operations services =
      selector.code wire qubit oracles operations services := rfl

/-- The original X program is exactly the fixed-operator specialization. -/
public lemma nativeCode_X :
    selector.nativeCode Gate.XOp wire qubit oracles operations services =
      selector.code wire qubit oracles operations services :=
  nativeCode_X_eq selector wire qubit oracles operations services

private lemma nativeSelectedPath_X_eq (store : Store ctx) :
    selector.nativeSelectedPath Gate.XOp wire qubit oracles operations services store =
      selector.selectedPath wire qubit oracles operations services store := by
  cases selector <;> rfl

/-- Transporting by the exact X program equality preserves the complete selected path. -/
public lemma nativeSelectedPath_X (store : Store ctx) :
    cast (congrArg Circuit.Path (nativeCode_X selector wire qubit oracles operations services))
        (selector.nativeSelectedPath Gate.XOp wire qubit oracles operations services store) =
      selector.selectedPath wire qubit oracles operations services store :=
  nativeSelectedPath_X_eq selector wire qubit oracles operations services store

private lemma nativeCount_X_eq
    (path : (selector.code wire qubit oracles operations services).Path) :
    selector.nativeCount Gate.XOp wire qubit oracles operations services path =
      selector.xCount wire qubit oracles operations services path := by
  cases selector <;> rfl

/-- The exact program equality transports every original path without changing its count. -/
public lemma nativeCount_X (path : (selector.code wire qubit oracles operations services).Path) :
    selector.nativeCount Gate.XOp wire qubit oracles operations services
        (cast (congrArg Circuit.Path
          (nativeCode_X selector wire qubit oracles operations services)).symm path) =
      selector.xCount wire qubit oracles operations services path :=
  nativeCount_X_eq selector wire qubit oracles operations services path

open scoped Classical in
/-- Both stored operand forms have the same complete selected-unitary execution law. -/
public lemma native_execute {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (operator : UnitaryOperator (Qubits 1))
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (selector.nativeCode operator wire qubit oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((if selector.isSet entry.1 then
          Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit
          else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1,
          (entry.2.2, selector.nativeSelectedPath operator wire qubit
            oracles operations services entry.1)))) := by
  cases selector with
  | bit input =>
      exact (Circuit.ifBitUnitary_execute (allowAllocation := false) input
        (Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit)
        (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)
        environment state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | outcome input =>
      exact (Circuit.ifOutcomeUnitary_execute (allowAllocation := false) input 1
        (Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit)
        (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)
        environment state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end QuantumAlg.Gate.ClassicalMask.Selector
