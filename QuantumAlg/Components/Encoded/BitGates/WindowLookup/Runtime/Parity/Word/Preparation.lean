/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Trace
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Execution.Time

/-! # Classical weight, quantum time and physical storage of the one-time preparation -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace

open Execution ClassicalWorkspace ClassicalRoutines.TerminalDecode ClassicalRoutines.Word
open ClassicalAlgorithms.TerminalDecode

noncomputable section

variable {extra : Nat} {inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (cells : Cells inner (shapes extra))

private lemma seed_size (indices : List (Fin (passes extra))) :
    (seed (services := services) cells indices).size = 7 * indices.length + 1 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [seed, Circuit.circuit_seq_size, ih]
    change 1 + 6 + (7 * rest.length + 1) = _
    rw [List.length_cons]
    omega

private lemma seed_resident (indices : List (Fin (passes extra)))
    (path : (seed (services := services) cells indices).Path) :
    (seed cells indices).peakResidentSpace path ≤ inner.residentSpace := by
  revert path
  induction indices with
  | nil =>
    intro path
    exact (Circuit.peakResidentSpace_id (model := Model .empty services) path).le
  | cons i rest ih =>
    rw [seed]
    intro path
    rw [Circuit.peakResidentSpace_seq]
    exact SpacePool.max_le (PowerOfTwo.into_resident_le (model := Model .empty services)
      (Registers.distance i) (slot cells (address i)) path.1) (ih path.2)

variable (measured : CInputRef inner (.bits (extra + 3)))

lemma setup_size : (setup (services := services) cells measured).size =
    6 * (extra + 3) + 7 * passes extra + 3 := by
  unfold setup
  rw [Circuit.circuit_seq_size, seed_size, into_size, List.length_finRange]
  omega

variable (path : (setup (services := services) cells measured).Path)

lemma setup_resident :
    (setup cells measured).peakResidentSpace path ≤ inner.residentSpace := by
  unfold setup at path ⊢
  rw [Circuit.peakResidentSpace_seq]
  exact SpacePool.max_le
    (terminalDecode_intoFromBitRefs_resident_le (model := Model .empty services)
      .littleEndian (fun i => .bitsGet measured i) (slot cells (maskSlot extra)) path.1)
    (seed_resident cells (List.finRange (passes extra)) path.2)

lemma setup_classical_cost :
    let weight := ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((setup cells measured).resourcePool path)
    extra + 3 + seedCost extra ≤ weight ∧ weight ≤ 2 * (extra + 3) + seedCost extra := by
  let events := (setup cells measured).eventTrace path
  have allPaid : events.map Resource.Event.classicalOperationWeight =
      events.map (fun _ => 1) := by
    apply List.map_congr_left
    intro event member
    obtain ⟨_, rfl⟩ := setup_classical cells measured path event member
    rfl
  have count : (events.map Resource.Event.classicalOperationWeight).sum = events.length := by
    rw [allPaid]
    simp
  dsimp only [Circuit.resourcePool]
  rw [ResourcePool.weightedCount_ofList, count]
  exact setup_length cells measured path

lemma setup_nonclassical (focus : Resource.Event (Model .empty services))
    (other : ∀ coordinate, focus ≠ .classicalOperation coordinate) :
    ResourcePool.count focus ((setup cells measured).resourcePool path) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro member
  obtain ⟨coordinate, actual⟩ := setup_classical cells measured path focus member
  exact other coordinate actual

lemma setup_quantumTime : (setup cells measured).quantumTime path = 0 := by
  have weight : ResourcePool.weightedCount Resource.Event.quantumDuration
      ((setup cells measured).resourcePool path) = 0 := by
    apply ResourcePool.weightedCount_eq_zero_of_mem
    intro event member
    obtain ⟨_, rfl⟩ := setup_classical cells measured path event member
    rfl
  exact Nat.eq_zero_of_le_zero
    (((setup cells measured).depth_le_weightedCount_of_pool_le
      Resource.Event.quantumDuration _ path le_rfl).trans_eq weight)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace
