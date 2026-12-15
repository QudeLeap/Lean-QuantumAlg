/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement

/-!
# Actual native transfer envelopes around a fixed hybrid arithmetic body

The division mode places the real temporary-N transfer around the body.
The multiplication mode places the inverse digit toggle before the body
and the forward toggle after it. Restoration still requires the actual
arithmetic body to retain the digit and selected control. The supplied body
is one fixed Circuit, including its
actual classical operations and complete history. It is never constructed
from a Store or replaced with a unitary dagger. The surrounding owner pays
and prepares all quantum storage; the body's allocation flag is preserved.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control

noncomputable section

open Execution EncodedBit

/-- Select the actual control chronology, independently of the arithmetic backend. -/
inductive Mode where
  | temporary
  | normal
  deriving DecidableEq

/-- The same fixed native gate and BitWord language used by both arithmetic backends. -/
abbrev model (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services

variable (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

def before : Mode → UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
  | .temporary => Window.Control.prepareProgram capacity stream width bounded
  | .normal => Window.Enable.inverseProgram capacity stream width bounded

def after : Mode → UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
  | .temporary => Window.Control.restoreProgram capacity stream width bounded
  | .normal => Window.Enable.program capacity stream width bounded

/-- Concrete positions of the original Window inside the complete physical runtime context. -/
structure Placement (capacity : Nat) (ctx : RuntimeCtx .quantum) where
  /-- An injective map names actual positions, leaving the complete complement present. -/
  position : Fin (Window.encoding capacity).width ↪ Fin ctx.systemCount
  /-- Every selected position has its actual original physical dimension. -/
  dimensions : ∀ index,
    ((QubitLayout.canonical (Window.encoding capacity).width).toQuantum.wire index).dimension =
      (ctx.quantumLayout.wire (position index)).dimension

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (placement : Placement capacity ctx)

/-- Relocate and embed this actual native construction without removing any ambient system. -/
def placed (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  UnitaryCircuit.placeAt (QubitLayout.canonical _).toQuantum ctx.quantumLayout
    placement.position placement.dimensions program

/-- The original event word survives actual physical placement, in the same order. -/
lemma placed_eventTrace (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    (placed capacity placement program).eventTrace = program.eventTrace :=
  UnitaryCircuit.placeAt_eventTrace _ _ placement.position placement.dimensions program

/-- Placement retains the complete original dependency expression. -/
lemma placed_eventDepth (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    (placed capacity placement program).eventDepth = program.eventDepth :=
  UnitaryCircuit.placeAt_eventDepth _ _ placement.position placement.dimensions program

/-- The complete operator acts at these actual positions, retaining its physical complement. -/
lemma placed_matrix (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (placed capacity placement program).matrix environment =
      UnitaryCircuit.operatorAt (QubitLayout.canonical _).toQuantum ctx.quantumLayout
        placement.position placement.dimensions (program.matrix environment) :=
  UnitaryCircuit.placeAt_matrix _ _ placement.position placement.dimensions program environment

/-- The fixed native code has exactly the same allocation permission as its enclosing body. -/
def native (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    Circuit (model services) ctx ctx allowAllocation :=
  .unitary (placed capacity placement program)

/-- The real hybrid child remains literally between the two paid native transfers. -/
def code (mode : Mode) (body : Circuit (model services) ctx ctx allowAllocation) :
    Circuit (model services) ctx ctx allowAllocation :=
  (native capacity placement (before capacity stream width bounded mode)).seq
    (body.seq (native capacity placement (after capacity stream width bounded mode)))

/-- Native Unit tails do not discard or recalculate any of the child's real outcomes. -/
def childPath (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation) :
    (code capacity stream width bounded placement mode body).Path ≃ body.Path where
  toFun path := path.2.1
  invFun path := ((), (path, ()))
  left_inv := by
    rintro ⟨⟨⟩, path, ⟨⟩⟩
    rfl
  right_inv := fun _ => rfl

/-- The exact ordered event word includes both transfers and the actual child's path. -/
lemma code_eventTrace (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (path : (code capacity stream width bounded placement mode body).Path) :
    (code capacity stream width bounded placement mode body).eventTrace path =
      (native capacity placement (before capacity stream width bounded mode)).eventTrace path.1 ++
        (body.eventTrace path.2.1 ++
          (native capacity placement (after capacity stream width bounded mode)).eventTrace
            path.2.2) := rfl

/-- Every actual body path keeps its own paid pool between the two real native pools. -/
lemma code_resourcePool (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (path : (code capacity stream width bounded placement mode body).Path) :
    (code capacity stream width bounded placement mode body).resourcePool path =
      (native capacity placement (before capacity stream width bounded mode)).resourcePool path.1 +
        (body.resourcePool path.2.1 +
          (native capacity placement (after capacity stream width bounded mode)).resourcePool
            path.2.2) := by
  change ResourcePool.ofList _ = _
  rw [code_eventTrace, ResourcePool.ofList_append, ResourcePool.ofList_append]
  rfl

/-- Full CQ composition retains Store, service, Reference, old history and all child outcomes. -/
lemma code_execute (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code capacity stream width bounded placement mode body).execute environment Reference state =
      ((native capacity placement (after capacity stream width bounded mode)).execute
        environment Reference
        (body.execute environment Reference
          ((native capacity placement (before capacity stream width bounded mode)).execute
            environment Reference state))).mapHistory (fun history =>
              (history.1, (history.2.1.1.1,
                (history.2.1.1.2, (history.2.1.2, history.2.2))))) := by
  unfold code
  rw [Circuit.execute_seq, Circuit.execute_seq]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
