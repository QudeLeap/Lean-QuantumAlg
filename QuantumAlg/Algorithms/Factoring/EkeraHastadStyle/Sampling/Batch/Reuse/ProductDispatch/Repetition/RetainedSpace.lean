/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.Space
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Space

/-! # Complete retained result and reset space on the actual chronological literal code -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

private abbrev scratchBudget (N : Nat) :=
  RuntimeRound.resetSpace (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

private lemma round_space_weaken (scratch result : SpacePool .quantum) (count : Nat)
    (frame : SpacePool .quantum) :
    scratch + frame ≤
      scratch + count • result + frame := by
  intro axis
  change scratch axis + frame axis ≤
    scratch axis + (count • result) axis + frame axis
  omega

private lemma visited_spaces (N : Nat)
    (ctx : RuntimeCtx .quantum) (sameWires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx)
    (count : Nat)
    (path : (codeFrom N ctx sameWires parameter cells count).Path)
    (frame : RuntimeCtx .quantum)
    (present : frame ∈
      (codeFrom N ctx sameWires parameter cells count).visitedContexts
        path) :
    frame.residentSpace ≤ scratchBudget N +
        count • SpacePool.ofShape (ProductDispatch.packedShape N) +
          ctx.residentSpace ∧
      frame.auxiliarySpace ≤ scratchBudget N +
        count • SpacePool.ofShape (ProductDispatch.packedShape N) +
          ctx.auxiliarySpace := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  induction count generalizing ctx frame with
  | zero =>
      change frame ∈ [ctx] at present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨fun _ => Nat.le_add_left _ _, fun _ => Nat.le_add_left _ _⟩
  | succ count ih =>
      let result : SpacePool .quantum :=
        SpacePool.ofShape (ProductDispatch.packedShape N)
      let nextCtx := RuntimeResults.next m ell width ctx
      let nextWires :=
        (RuntimeResults.shortDLP_runtimeResult_next_wires m ell width ctx).trans sameWires
      let nextParameter := parameter.underRetained ctx.canonicalFreshKey
        (ProductDispatch.packedShape N) ctx.canonicalFreshKey_fresh
      let nextCells := fun index => (cells index).underRetained ctx.canonicalFreshKey
        (ProductDispatch.packedShape N) ctx.canonicalFreshKey_fresh
      let first := round N nextWires nextParameter nextCells (RuntimeResults.head m ell width ctx)
      let later := codeFrom N nextCtx nextWires nextParameter nextCells count
      have resident : RuntimeRound.resetSpace m ell width + count • result + nextCtx.residentSpace =
          RuntimeRound.resetSpace m ell width + (count + 1) • result + ctx.residentSpace := by
        rw [show nextCtx.residentSpace = result + ctx.residentSpace from
          RuntimeCtx.residentSpace_addRetained ctx ctx.canonicalFreshKey
            (ProductDispatch.packedShape N) ctx.canonicalFreshKey_fresh,
          succ_nsmul]
        ac_rfl
      have auxiliary :
          RuntimeRound.resetSpace m ell width + count • result + nextCtx.auxiliarySpace =
          RuntimeRound.resetSpace m ell width + (count + 1) • result + ctx.auxiliarySpace := by
        rw [show nextCtx.auxiliarySpace = result + ctx.auxiliarySpace from
          RuntimeCtx.auxiliarySpace_addRetained ctx ctx.canonicalFreshKey
            (ProductDispatch.packedShape N) ctx.canonicalFreshKey_fresh,
          succ_nsmul]
        ac_rfl
      change frame ∈ List.append (α := RuntimeCtx .quantum) [ctx, nextCtx]
        (List.append (α := RuntimeCtx .quantum)
          (first.visitedContexts path.2.1) (later.visitedContexts path.2.2)) at present
      simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        at present
      rcases present with (rfl | rfl) | firstPresent | laterPresent
      · exact ⟨fun _ => Nat.le_add_left _ _, fun _ => Nat.le_add_left _ _⟩
      · exact ⟨(show nextCtx.residentSpace ≤
              RuntimeRound.resetSpace m ell width + count • result + nextCtx.residentSpace from
            fun _ => Nat.le_add_left _ _).trans_eq resident,
          (show nextCtx.auxiliarySpace ≤
              RuntimeRound.resetSpace m ell width + count • result + nextCtx.auxiliarySpace from
            fun _ => Nat.le_add_left _ _).trans_eq auxiliary⟩
      · let firstPath : first.Path := path.2.1
        have firstSpace := round_spaces N nextWires nextParameter nextCells
          (RuntimeResults.head m ell width ctx) firstPath
        have firstResident :=
          (Circuit.residentSpace_le_peak_of_visited first firstPath frame firstPresent).trans
            firstSpace.1
        have firstAuxiliary :=
          (Circuit.auxiliarySpace_le_peak_of_visited first firstPath frame firstPresent).trans
            firstSpace.2
        exact ⟨(firstResident.trans
            (round_space_weaken (RuntimeRound.resetSpace m ell width) result count
              nextCtx.residentSpace)).trans_eq resident,
          (firstAuxiliary.trans
            (round_space_weaken (RuntimeRound.resetSpace m ell width) result count
              nextCtx.auxiliarySpace)).trans_eq
            auxiliary⟩
      · have laterSpaces := ih nextCtx nextWires nextParameter nextCells path.2.2 frame laterPresent
        exact ⟨laterSpaces.1.trans_eq resident, laterSpaces.2.trans_eq auxiliary⟩

/-- Resident peak includes every retained outcome and the shared bank of reset result cells. -/
lemma codeFrom_resident_le (N : Nat)
    (ctx : RuntimeCtx .quantum) (sameWires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx)
    (count : Nat)
    (path : (codeFrom N ctx sameWires parameter cells count).Path) :
    (codeFrom N ctx sameWires parameter cells count).peakResidentSpace
      path ≤
      scratchBudget N +
        count • SpacePool.ofShape (ProductDispatch.packedShape N) +
          ctx.residentSpace :=
  Circuit.peakResidentSpace_le_of_visited _ path _ (fun frame present =>
    (visited_spaces N ctx sameWires parameter cells count
      path frame present).1)

/-- Auxiliary peak follows the same actual retained cells, without adding another quantum bank. -/
lemma codeFrom_auxiliary_le (N : Nat)
    (ctx : RuntimeCtx .quantum) (sameWires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx)
    (count : Nat)
    (path : (codeFrom N ctx sameWires parameter cells count).Path) :
    (codeFrom N ctx sameWires parameter cells count).peakAuxiliarySpace
      path ≤
      scratchBudget N +
        count • SpacePool.ofShape (ProductDispatch.packedShape N) +
          ctx.auxiliarySpace :=
  Circuit.peakAuxiliarySpace_le_of_visited _ path _ (fun frame present =>
    (visited_spaces N ctx sameWires parameter cells count
      path frame present).2)

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
