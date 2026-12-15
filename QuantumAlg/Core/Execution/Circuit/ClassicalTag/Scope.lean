/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Allocation.Intermediate
import all QuantumAlg.Core.Execution.Circuit.ClassicalTag.Workspace
import all QuantumAlg.Core.Execution.Circuit.Marginal

/-! # A reference partial trace through arbitrary endomorphic circuits with lexical storage -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma execute_decodeReferenceTag_sameContext
    {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    (fixed : pre = post)
    {Reference Tag : Register} {H : Type} [Fintype H]
    (state : State pre (Tag.prod Reference) (model.HiddenState × H)) :
    code.execute environment Reference (State.decodeOracleTag state) =
      State.decodeExecutionTag (code.execute environment (Tag.prod Reference) state) := by
  induction code generalizing Reference Tag H with
  | id => exact id_decodeReferenceTag environment state
  | classical application => exact classical_decodeReferenceTag environment application state
  | classicalQuery application =>
      exact classicalQuery_decodeReferenceTag environment application state
  | unitary program => exact unitary_decodeReferenceTag environment program state
  | @operandGate gates oracles ctx operations services _ _ _ _ application =>
      exact execute_decodeReferenceTag (model := .quantum gates oracles operations services)
        (.operandGate application) environment state
  | @wordQuery gates oracles ctx operations services _ _ _ application =>
      exact execute_decodeReferenceTag (model := .quantum gates oracles operations services)
        (.wordQuery application) environment state
  | measureZ wire output => exact measureZ_decodeReferenceTag environment wire output state
  | retain ctx key shape fresh =>
      apply False.elim
      apply fresh
      rw [fixed]
      exact List.mem_cons_self
  | prepareZero ctx key layout fresh disjoint =>
      apply False.elim
      apply fresh
      rw [fixed]
      exact List.mem_cons_self
  | workspace ctx key shape fresh body bodyIH =>
      rw [execute_workspace, execute_workspace, pushed_oracle_tag, bodyIH environment rfl,
        popped_execution_tag]
  | seq first second firstIH secondIH =>
      cases fixed
      cases first.sameContext_of_seq second
      exact sequence_tagNatural
        (fun Reference {_} _ original => interpret first environment Reference original)
        (fun Reference {_} _ original => interpret second environment Reference original)
        (fun {_ _ _} _ original => firstIH environment rfl original)
        (fun {_ _ _} _ original => secondIH environment rfl original)
        (fun Reference {_ _} _ _ original update =>
          second.execute_mapHistory environment Reference original update) state
  | ifBit input first second firstIH secondIH =>
      exact conditionalPreserving_tagNatural (fun store => (store.read input).toBool)
        (fun Reference {_} _ original => interpret first environment Reference original)
        (fun Reference {_} _ original => interpret second environment Reference original)
        (fun {_ _ _} _ original => firstIH environment fixed original)
        (fun {_ _ _} _ original => secondIH environment fixed original) state
  | ifOutcome input target first second firstIH secondIH =>
      exact conditionalPreserving_tagNatural
        (fun store => decide ((store.read input).toFin = target))
        (fun Reference {_} _ original => interpret first environment Reference original)
        (fun Reference {_} _ original => interpret second environment Reference original)
        (fun {_ _ _} _ original => firstIH environment fixed original)
        (fun {_ _ _} _ original => secondIH environment fixed original) state
  | iterate count body bodyIH =>
      exact iterate_decodeReferenceTag environment body
        (fun {_ _ _} _ original => bodyIH environment fixed original) count state
  | @embed model _ _ _ placement body _ =>
      exact execute_decodeReferenceTag (model := model) (.embed placement body) environment state
  | quantumLayoutView view body _ =>
      exact execute_decodeReferenceTag (.quantumLayoutView view body) environment state
  | parallelClassical join separate first second _ _ =>
      exact execute_decodeReferenceTag (.parallelClassical join separate first second)
        environment state
  | parallelQuantum join separate first second _ _ =>
      exact execute_decodeReferenceTag (.parallelQuantum join separate first second)
        environment state

/-- Tracing an untouched reference factor commutes with the same-context execution. -/
private lemma execute_forgetReferenceFrame_sameContext
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (code : Circuit model ctx ctx allowAllocation) (environment : model.Environment)
    {Reference Frame : Register} {H : Type} [Fintype H]
    (state : State ctx (Frame.prod Reference) (model.HiddenState × H)) :
    code.execute environment Reference state.forgetReferenceFrame =
      (code.execute environment (Frame.prod Reference) state).forgetReferenceFrame := by
  calc
    _ = code.execute environment Reference ((State.decodeOracleTag state).mapHistory
        (fun record => (record.1, record.2.1))) :=
      congrArg (code.execute environment Reference)
        (State.decodeOracleTag_forgetReferenceFrame state).symm
    _ = (code.execute environment Reference (State.decodeOracleTag state)).mapHistory
        (fun record => (record.1, (record.2.1.1, record.2.2))) :=
      code.execute_mapHistory environment Reference (State.decodeOracleTag state) Prod.fst
    _ = (State.decodeExecutionTag
        (code.execute environment (Frame.prod Reference) state)).mapHistory
        (fun record => (record.1, (record.2.1.1, record.2.2))) :=
      congrArg (fun current :
          State ctx Reference (model.HiddenState × ((H × Frame.Index) × code.Path)) =>
        current.mapHistory (fun record => (record.1, (record.2.1.1, record.2.2))))
        (code.execute_decodeReferenceTag_sameContext environment rfl state)
    _ = _ := State.decodeExecutionTag_forgetReferenceFrame _

end

end QuantumAlg.Circuit
