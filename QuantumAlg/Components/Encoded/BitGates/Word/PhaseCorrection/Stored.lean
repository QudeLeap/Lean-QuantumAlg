/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Core.Execution.QubitReadouts

/-! # Fixed native corrections driven by individual retained result cells

The complete measured result determines the product in the execution law.
The circuit stores only one fixed native correction and an identity arm per
result position.
-/

namespace QuantumAlg.EncodedBit.Word.PhaseCorrection.Stored

noncomputable section

open Execution

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {ctx : RuntimeCtx .quantum} {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {allowAllocation : Bool} {width : Nat}
  (result : CInputRef ctx (.fixedVector width (.finite 2)))
  (correction : Fin width → UnitaryCircuit gates oracles ctx.quantumLayout)

private def atValue (index : Fin width) (value : Fin 2) :
    UnitaryCircuit gates oracles ctx.quantumLayout :=
  if value.val = 1 then correction index
  else .identity gates oracles ctx.quantumLayout

private def position (index : Fin width) :
    Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
  Circuit.finiteSelectedUnitary (.vectorGet result index) (atValue correction index)

/-- One fixed arm reads each of the listed positions in order. -/
def code : List (Fin width) →
    Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation
  | [] => .unitary (.identity gates oracles ctx.quantumLayout)
  | index :: rest => (position result correction index).seq (code rest)

/-- Read the real bit at each chronological step while leaving the Store unchanged. -/
def record : (positions : List (Fin width)) → (store : Store ctx) →
    (code (operations := operations) (services := services) (allowAllocation := allowAllocation)
      result correction positions).Path
  | [], _ => ()
  | index :: rest, store =>
      (Circuit.finiteSelectedPath (.vectorGet result index) (atValue correction index)
        (store.read (.vectorGet result index)).toFin, record rest store)

/-- The original sparse native product contains only the positions whose measured bit is one. -/
def selected (bits : Fin width → Bool) : List (Fin width) →
    UnitaryCircuit gates oracles ctx.quantumLayout
  | [] => .identity gates oracles ctx.quantumLayout
  | index :: rest =>
      if bits index then (correction index).seq (selected bits rest) else selected bits rest

private def Realizes
    (body : Circuit (.quantum gates oracles operations services)
      ctx ctx allowAllocation)
    (native : Store ctx → UnitaryCircuit gates oracles ctx.quantumLayout)
    (path : Store ctx → body.Path) : Prop :=
  ∀ (environment : (ExecutionModel.quantum gates oracles operations
    services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    body.execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((native entry.1).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1))))

private lemma position_realizes (index : Fin width) :
    Realizes (position (operations := operations) (services := services)
      (allowAllocation := allowAllocation) result correction index)
      (fun store => atValue correction index (store.read (.vectorGet result index)).toFin)
      (fun store => Circuit.finiteSelectedPath (.vectorGet result index) (atValue correction index)
        (store.read (.vectorGet result index)).toFin) := by
  intro environment reference history _ state
  exact (Circuit.finiteSelectedUnitary_execute (.vectorGet result index)
    (atValue correction index) environment state).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma selected_cons_matrix (store : Store ctx) (index : Fin width)
    (rest : List (Fin width)) (environment : oracles.Interpretation) :
    (selected correction (QubitReadouts.mask (store.read result))
      (index :: rest)).matrix environment =
      (selected correction (QubitReadouts.mask (store.read result)) rest).matrix environment *
        (atValue correction index (store.read (.vectorGet result index)).toFin).matrix
          environment := by
  have sameRead : (store.read (.vectorGet result index)).toFin =
      ((store.read result).get index).toFin := rfl
  rw [sameRead]
  by_cases chosen : ((store.read result).get index).toFin.val = 1
  · simp [selected, QubitReadouts.mask, chosen, atValue, UnitaryCircuit.seq_matrix]
  · simp [selected, QubitReadouts.mask, chosen, atValue, UnitaryCircuit.identity_matrix]

/-- The full actual execution retains the joint hidden state, paths, and Reference. -/
lemma code_realizes (positions : List (Fin width)) :
    Realizes (code (operations := operations) (services := services)
      (allowAllocation := allowAllocation) result correction positions)
      (fun store => selected correction (QubitReadouts.mask (store.read result)) positions)
      (record result correction positions) := by
  induction positions with
  | nil =>
      intro environment reference history _ state
      exact (Circuit.execute_unitary environment state
        (.identity gates oracles ctx.quantumLayout)).trans
        (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)
  | cons index rest ih =>
      intro environment reference history _ state
      let first := position (operations := operations) (services := services)
        (allowAllocation := allowAllocation) result correction index
      let tail := code (operations := operations) (services := services)
        (allowAllocation := allowAllocation) result correction rest
      let firstPath : Store ctx → first.Path := fun store =>
        Circuit.finiteSelectedPath (.vectorGet result index) (atValue correction index)
          (store.read (.vectorGet result index)).toFin
      have actual := Circuit.execute_sequenceStoreUnitaryRecord first tail
        (fun store => (store, firstPath store)) (fun store => (store, record result correction
          rest store))
        (fun store => (atValue correction index (store.read (.vectorGet result index)).toFin).matrix
          environment.quantum)
        (fun store => (selected correction (QubitReadouts.mask (store.read result)) rest).matrix
          environment.quantum)
        environment (position_realizes result correction index environment) (ih environment)
        reference state
      refine actual.trans ?_
      have operators := funext fun entry : Store ctx × (services.HiddenState × history) =>
        congrArg (fun operator => UnitaryOperator.prodTensor operator
          (1 : UnitaryOperator reference))
          (selected_cons_matrix result correction entry.1 index rest environment.quantum).symm
      change (_ : State ctx reference _) = _
      rw [operators]
      rfl


/-- Extract the exact native unitary sequence from any syntactic path. -/
def nativeOnPath : (positions : List (Fin width)) →
    (code (operations := operations) (services := services) (allowAllocation := allowAllocation)
      result correction positions).Path → UnitaryCircuit gates oracles ctx.quantumLayout
  | [], _ => .identity gates oracles ctx.quantumLayout
  | index :: rest, path =>
      (atValue correction index (Circuit.finiteSelectedValue (.vectorGet result index)
        (atValue correction index) path.1)).seq (nativeOnPath rest path.2)

/-- Native occurrences and the full dependency expression follow the stored path. -/
lemma events_of_path (positions : List (Fin width))
    (path : (code (operations := operations) (services := services) (allowAllocation :=
      allowAllocation) result correction positions).Path) :
    (code result correction positions).eventTrace path =
        (nativeOnPath result correction positions path).eventTrace operations services ∧
      (code result correction positions).eventDepth path =
        (nativeOnPath result correction positions path).eventDepth operations services := by
  induction positions with
  | nil => exact ⟨rfl, rfl⟩
  | cons index rest ih =>
      let first := position (operations := operations) (services := services)
        (allowAllocation := allowAllocation) result correction index
      let tail := code (operations := operations) (services := services)
        (allowAllocation := allowAllocation) result correction rest
      change (first.seq tail).eventTrace path = _ ∧ (first.seq tail).eventDepth path = _
      obtain ⟨tailTrace, tailDepth⟩ := ih path.2
      have firstTrace := Circuit.finiteSelectedUnitary_eventTrace (.vectorGet result index)
        (atValue correction index) path.1
      have firstDepth := Circuit.finiteSelectedUnitary_eventDepth (.vectorGet result index)
        (atValue correction index) path.1
      dsimp only [nativeOnPath]
      exact ⟨congrArg₂ List.append firstTrace tailTrace,
        congrArg₂ DepthExpr.seq firstDepth tailDepth⟩


end

end QuantumAlg.EncodedBit.Word.PhaseCorrection.Stored
