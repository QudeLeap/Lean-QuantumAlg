/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Seed.Program
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Scope.Runtime

/-!
# The original paid five-array scope inside the actual stored-modulus lifetime

The same G5 preparation and resident seed feed one real modulus scope. Its five
lexical arrays surround paid construction and the supplied fixed continuation.
The constructor receives structural parameters and references only. No numerical
specification selects executable syntax or replaces the original source tables.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables

noncomputable section

open Execution EncodedBit ClassicalWorkspace ClassicalRoutines.EllipticCurve

namespace Five

variable {outer : RuntimeCtx .quantum} {width window rowCount : Nat}
  (frame : WindowTables.Outer.Frame outer width rowCount)

/-- The original builder frame at the deepest of the five actual workspace entries. -/
def frameAt (row : Fin rowCount) :
    WindowTables.TableFrame (context5 outer width window) width (2 ^ window) :=
  frame.tableFrame (transport5 outer width window) (package5 outer width window).cells
    (package5 outer width window).distinct (package5 outer width window).separated row

/-- The interpreter enters precisely the five actual classical workspaces. -/
def pushState (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference History) :
    State (context5 outer width window) Reference History :=
  ((((state.pushWorkspace outer.canonicalFreshKey (shape width window)
    outer.canonicalFreshKey_fresh).pushWorkspace
    (context1 outer width window).canonicalFreshKey (shape width window)
    (context1 outer width window).canonicalFreshKey_fresh).pushWorkspace
    (context2 outer width window).canonicalFreshKey (shape width window)
    (context2 outer width window).canonicalFreshKey_fresh).pushWorkspace
    (context3 outer width window).canonicalFreshKey (shape width window)
    (context3 outer width window).canonicalFreshKey_fresh).pushWorkspace
    (context4 outer width window).canonicalFreshKey (shape width window)
    (context4 outer width window).canonicalFreshKey_fresh

/-- The actual five lexical removals preserve the complete chronological label. -/
def popState (Reference : Register) {History : Type} [Fintype History]
    (state : State (context5 outer width window) Reference History) :
    State outer Reference History :=
  State.popWorkspace outer.canonicalFreshKey (shape width window) outer.canonicalFreshKey_fresh
    (State.popWorkspace (context1 outer width window).canonicalFreshKey (shape width window)
      (context1 outer width window).canonicalFreshKey_fresh
      (State.popWorkspace (context2 outer width window).canonicalFreshKey (shape width window)
        (context2 outer width window).canonicalFreshKey_fresh
        (State.popWorkspace (context3 outer width window).canonicalFreshKey (shape width window)
          (context3 outer width window).canonicalFreshKey_fresh
          (State.popWorkspace (context4 outer width window).canonicalFreshKey (shape width window)
            (context4 outer width window).canonicalFreshKey_fresh state))))

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  [BitWord.Selected (.quantum gates oracles operations services)]

/-- Expanding only the fixed five scope indices leaves exactly the original actual program. -/
lemma scope_eq_workspaces (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport outer inner →
      outer.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix outer inner →
      WindowTables.TableFrame inner width (2 ^ window) →
        Circuit (.quantum gates oracles operations services) inner inner) :
    frame.withConstructedRuntimeQuantumTables row body =
      Circuit.workspace (model := .quantum gates oracles operations services)
        outer outer.canonicalFreshKey (shape width window)
        outer.canonicalFreshKey_fresh
        (Circuit.workspace (model := .quantum gates oracles operations services)
            (context1 outer width window)
          (context1 outer width window).canonicalFreshKey (shape width window)
          (context1 outer width window).canonicalFreshKey_fresh
          (Circuit.workspace (model := .quantum gates oracles operations services)
            (context2 outer width window)
            (context2 outer width window).canonicalFreshKey (shape width window)
            (context2 outer width window).canonicalFreshKey_fresh
            (Circuit.workspace (model := .quantum gates oracles operations services)
            (context3 outer width window)
              (context3 outer width window).canonicalFreshKey (shape width window)
              (context3 outer width window).canonicalFreshKey_fresh
              (Circuit.workspace (model := .quantum gates oracles operations services)
            (context4 outer width window)
                (context4 outer width window).canonicalFreshKey (shape width window)
                (context4 outer width window).canonicalFreshKey_fresh
                (.seq (frameAt frame row).runtimeCircuit
                  (body (transport5 outer width window) (wires outer width window)
                    (entryPrefix outer width window) (frameAt frame row))))))) := rfl

/-- The continuation receives the actual paid construction after all five lexical pushes. -/
def entryState (row : Fin rowCount)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :=
  (frameAt (window := window) frame row).runtimeCircuit.execute environment Reference
    (pushState Reference state)

/-- The original scope executes that same entry and then releases precisely its five arrays. -/
lemma scope_execute (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport outer inner →
      outer.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix outer inner →
      WindowTables.TableFrame inner width (2 ^ window) →
        Circuit (.quantum gates oracles operations services) inner inner)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    (frame.withConstructedRuntimeQuantumTables row body).execute environment Reference state =
      popState Reference
        (((body (transport5 outer width window) (wires outer width window)
          (entryPrefix outer width window) (frameAt frame row)).execute environment Reference
            (entryState frame row environment Reference state)).mapHistory
              (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))) := by
  change (Circuit.workspace (model := .quantum gates oracles operations services)
        outer outer.canonicalFreshKey (shape width window)
        outer.canonicalFreshKey_fresh
        (Circuit.workspace (model := .quantum gates oracles operations services)
            (context1 outer width window)
          (context1 outer width window).canonicalFreshKey (shape width window)
          (context1 outer width window).canonicalFreshKey_fresh
          (Circuit.workspace (model := .quantum gates oracles operations services)
            (context2 outer width window)
            (context2 outer width window).canonicalFreshKey (shape width window)
            (context2 outer width window).canonicalFreshKey_fresh
            (Circuit.workspace (model := .quantum gates oracles operations services)
            (context3 outer width window)
              (context3 outer width window).canonicalFreshKey (shape width window)
              (context3 outer width window).canonicalFreshKey_fresh
              (Circuit.workspace (model := .quantum gates oracles operations services)
            (context4 outer width window)
                (context4 outer width window).canonicalFreshKey (shape width window)
                (context4 outer width window).canonicalFreshKey_fresh
                (.seq (frameAt frame row).runtimeCircuit
                  (body (transport5 outer width window) (wires outer width window)
                    (entryPrefix outer width window) (frameAt frame row)))))))).execute
                      environment Reference state = _
  simp only [Circuit.execute_workspace, Circuit.execute_seq]
  rfl

end Five

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (services : ClassicalOracleModel)

/-- The same actual per-window scope allocates, constructs, consumes and releases its arrays. -/
def scope (window : Nat) (row : Fin (2 * (baseCount + 1)))
    (body : ∀ {inner : RuntimeCtx .quantum},
      Transport (Seed.scratchCtx base w capacity baseCount empty) inner →
      (Seed.scratchCtx base w capacity baseCount empty).quantumLayout.wires =
        inner.quantumLayout.wires →
      WorkspacePrefix (Seed.scratchCtx base w capacity baseCount empty) inner →
      WindowTables.TableFrame inner w (2 ^ window) →
        Circuit (StoredWordInput.model services) inner inner) :
    Circuit (StoredWordInput.model services) (Seed.scratchCtx base w capacity baseCount empty)
      (Seed.scratchCtx base w capacity baseCount empty) :=
  (scratchFrame base w capacity baseCount empty).withConstructedRuntimeQuantumTables row body

/-- One original G5 record and paid resident seed supply the real five-array scope. -/
def code (input : CInputRef base (Input.shape w capacity))
    (window : Nat) (row : Fin (2 * (baseCount + 1)))
    (body : ∀ {inner : RuntimeCtx .quantum},
      Transport (Seed.scratchCtx base w capacity baseCount empty) inner →
      (Seed.scratchCtx base w capacity baseCount empty).quantumLayout.wires =
        inner.quantumLayout.wires →
      WorkspacePrefix (Seed.scratchCtx base w capacity baseCount empty) inner →
      WindowTables.TableFrame inner w (2 ^ window) →
        Circuit (StoredWordInput.model services) inner inner) :
    Circuit (StoredWordInput.model services) base (context base w capacity baseCount empty) :=
  Seed.withScope base w capacity baseCount empty services input
    (scope base w capacity baseCount empty services window row body)

end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
