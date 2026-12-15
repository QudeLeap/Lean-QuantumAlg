/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Space
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Trace.Bounds

/-! # Separate auxiliary reserve of the complete borrowed-input DLP run -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private def HasInputSpace {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (axis : SpaceAxis kind) (borrowed : Nat) : Prop :=
  SpacePool.count axis ctx.residentSpace = SpacePool.count axis ctx.auxiliarySpace + borrowed

/-- Literal allocations in a path add equal resident and auxiliary space and preserve the frame. -/
private lemma visited_hasInputSpace {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocate : Bool} (code : Circuit model pre post allocate) (axis : SpaceAxis model.kind)
    (borrowed : Nat) (frame : HasInputSpace pre axis borrowed) :
    ∀ path : code.Path, ∀ visit ∈ code.visitedContexts path, HasInputSpace visit axis borrowed := by
  induction code with
  | id | classical | classicalQuery | unitary | operandGate | wordQuery | measureZ
  | embed | quantumLayoutView | parallelClassical | parallelQuantum =>
      intro path visit present
      rw [List.mem_singleton.mp present]
      exact frame
  | retain entries key shape fresh =>
      intro path visit present
      rcases List.mem_cons.mp present with same | later
      · rw [same]
        exact frame
      · rw [List.mem_singleton.mp later]
        unfold HasInputSpace at *
        simp only [RuntimeCtx.residentSpace_addRetained, RuntimeCtx.auxiliarySpace_addRetained,
          SpacePool.count_add]
        omega
  | prepareZero entries key layout fresh separate =>
      intro path visit present
      rcases List.mem_cons.mp present with same | later
      · rw [same]
        exact frame
      · rw [List.mem_singleton.mp later]
        unfold HasInputSpace at *
        simp only [RuntimeCtx.residentSpace_addOwnedLayout,
          RuntimeCtx.auxiliarySpace_addOwnedLayout,
          SpacePool.count_add]
        omega
  | seq first second firstIH secondIH =>
      intro path visit present
      rcases List.mem_append.mp present with earlier | later
      · exact firstIH axis frame path.1 visit earlier
      · exact secondIH axis (firstIH axis frame path.1 _ (first.output_mem_visitedContexts path.1))
          path.2 visit later
  | ifBit _ first second firstIH secondIH | ifOutcome _ _ first second firstIH secondIH =>
      intro path visit present
      cases path with
      | inl selected => exact firstIH axis frame selected visit present
      | inr selected => exact secondIH axis frame selected visit present
  | iterate _ body ih =>
      intro path visit present
      rcases List.mem_cons.mp present with same | later
      · rw [same]
        exact frame
      · obtain ⟨part, member, there⟩ := List.mem_flatten.mp later
        obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
        exact ih axis frame (path index) visit there
  | workspace entries key shape fresh body ih =>
      intro path visit present
      rcases List.mem_cons.mp present with same | later
      · rw [same]
        exact frame
      · rcases List.mem_append.mp later with inside | final
        · refine ih axis ?_ path visit inside
          unfold HasInputSpace at *
          simp only [RuntimeCtx.residentSpace_addWorkspace, RuntimeCtx.auxiliarySpace_addWorkspace,
            SpacePool.count_add]
          omega
        · rw [List.mem_singleton.mp final]
          exact frame

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

/-- Borrowed input cells are excluded from the independent auxiliary pool. -/
public def auxiliaryBudget : SpacePool .quantum :=
  runtimeScratchSpace geometry G + (resultContext geometry G).auxiliarySpace

private lemma input_hasInputSpace (axis : SpaceAxis .quantum) :
    HasInputSpace (inputContext geometry G) axis
      ((inputContext geometry G).residentSpace axis) := by
  have target := RuntimeCtx.auxiliarySpace_addBorrowedInput (generatorContext geometry G)
    ⟨2⟩ (groupShape G) (targetFresh geometry G)
  have generator := RuntimeCtx.auxiliarySpace_addBorrowedInput (orderContext geometry)
    ⟨1⟩ (groupShape G) (generatorFresh geometry)
  have order := RuntimeCtx.auxiliarySpace_addBorrowedInput (empty : RuntimeCtx .quantum)
    ⟨0⟩ (.unsignedWord (geometry.orderWidth + 1)) (by decide)
  have auxiliary : (inputContext geometry G).auxiliarySpace = 0 :=
    target.trans (generator.trans order)
  unfold HasInputSpace
  rw [auxiliary, SpacePool.count_zero, Nat.zero_add]
  rfl

/-- Every complete path respects the separate role-based live-space allowance. -/
lemma run_auxiliary_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (run geometry G fits).code.Path) :
    (run geometry G fits).code.peakAuxiliarySpace path ≤ auxiliaryBudget geometry G := by
  let code := (run geometry G fits).code
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visit present axis
  have visitedSpace := visited_hasInputSpace code axis _ (input_hasInputSpace geometry G axis)
    path visit present
  have finalSpace := visited_hasInputSpace code axis _ (input_hasInputSpace geometry G axis)
    path (resultContext geometry G) (code.output_mem_visitedContexts path)
  have bounded := (code.residentSpace_le_peak_of_visited path visit present).trans
    (run_resident_le geometry G fits path) axis
  unfold HasInputSpace at visitedSpace finalSpace
  change SpacePool.count axis visit.residentSpace ≤
    SpacePool.count axis (runtimeScratchSpace geometry G + (resultContext geometry G).residentSpace)
    at bounded
  change SpacePool.count axis visit.auxiliarySpace ≤
    SpacePool.count axis
      (runtimeScratchSpace geometry G + (resultContext geometry G).auxiliarySpace)
  simp only [SpacePool.count_add] at bounded ⊢
  omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
