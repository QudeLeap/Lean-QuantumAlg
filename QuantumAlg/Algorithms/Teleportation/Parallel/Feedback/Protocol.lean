/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Original
import all QuantumAlg.Algorithms.Teleportation.Parallel.Construction
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State.History

/-!
# Original measured teleportation with fixed parallel feedback

Alice's native word and the actual measurement sequence are unchanged. The
two fixed feedback banks read the same cells in that returned Store. A
bijection preserves the complete three-stage execution history, and the
full output state agrees with the original measured protocol on every
Store, hidden state and reference-correlated subnormalized input.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private def alice (count : Nat) :
    Circuit Parallel.model (Parallel.context count) (Parallel.context count) false :=
  .unitary (onContext count (aliceWord count))

private def measured (count : Nat) :
    Circuit Parallel.model (Parallel.context count) (Parallel.context count) false :=
  Circuit.measurementSequence (readouts count)

/-- The original two physical stages followed by the fixed, genuinely parallel X and Z banks. -/
abbrev program (count : Nat) :
    Circuit Parallel.model (Parallel.context count) (Parallel.context count) false :=
  Parallel.code count

private abbrev OriginalProtocolPath (count : Nat) :=
  (alice count).Path × ((measured count).Path × OriginalCorrectionPath count)

/-- Every complete new path retains the original Alice and measurement paths unchanged. -/
def programPathEquiv (count : Nat) : (program count).Path ≃ OriginalProtocolPath count :=
  (Equiv.refl (alice count).Path).prodCongr
    ((Equiv.refl (measured count).Path).prodCongr (originalPathEquiv count))

private def prefixReference {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first : Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register)
    {History RightPath : Type} [Fintype History] [Fintype RightPath]
    (right : State ctx Reference (model.HiddenState × (History × first.Path)) →
      State ctx Reference (model.HiddenState × ((History × first.Path) × RightPath)))
    (state : State ctx Reference (model.HiddenState × History)) :
    State ctx Reference (model.HiddenState × (History × (first.Path × RightPath))) :=
  (right (first.execute environment Reference state)).mapHistory
    (fun record => (record.1, (record.2.1.1, (record.2.1.2, record.2.2))))

private lemma prefix_equation {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first left : Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register)
    {History RightPath : Type} [Fintype History] [Fintype RightPath]
    (paths : left.Path ≃ RightPath)
    (right : State ctx Reference (model.HiddenState × (History × first.Path)) →
      State ctx Reference (model.HiddenState × ((History × first.Path) × RightPath)))
    (equation : ∀ state : State ctx Reference (model.HiddenState × (History × first.Path)),
      (left.execute environment Reference state).mapHistory
          (fun record => (record.1, (record.2.1, paths record.2.2))) =
        right state)
    (state : State ctx Reference (model.HiddenState × History)) :
    ((first.seq left).execute environment Reference state).mapHistory
        (fun record => (record.1,
          (record.2.1, ((Equiv.refl first.Path).prodCongr paths) record.2.2))) =
      prefixReference first environment Reference right state := by
  have actual := equation (first.execute environment Reference state)
  have moved := congrArg
    (fun output : State ctx Reference
        (model.HiddenState × ((History × first.Path) × RightPath)) =>
      output.mapHistory
        (fun record => (record.1, (record.2.1.1, (record.2.1.2, record.2.2))))) actual
  rw [Circuit.execute_seq]
  unfold prefixReference
  refine Eq.trans ?_ moved
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private def referenceProtocol (count : Nat) (environment : Parallel.model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (Parallel.model.HiddenState × History)) :
    State (Parallel.context count) Reference
      (Parallel.model.HiddenState × (History × OriginalProtocolPath count)) :=
  prefixReference (alice count) environment Reference
    (prefixReference (measured count) environment Reference
      (originalCorrection count environment Reference)) state

/-- The actual measured protocol keeps the entire original state and all chronological paths. -/
lemma program_execute_original (count : Nat) (environment : Parallel.model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (Parallel.model.HiddenState × History)) :
    ((program count).execute environment Reference state).mapHistory
        (fun record => (record.1, (record.2.1, programPathEquiv count record.2.2))) =
      referenceProtocol count environment Reference state := by
  have measuredEquation (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State (Parallel.context count) Ref (Parallel.model.HiddenState × Past)) :=
    prefix_equation (measured count) (code count .empty .empty .empty) environment Ref
      (originalPathEquiv count) (originalCorrection count environment Ref)
      (code_execute_originalBranch count environment Ref) initial
  exact prefix_equation (alice count) ((measured count).seq (code count .empty .empty .empty))
    environment Reference
    ((Equiv.refl (measured count).Path).prodCongr (originalPathEquiv count))
    (prefixReference (measured count) environment Reference
      (originalCorrection count environment Reference))
    (fun initial => measuredEquation Reference initial) state

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
