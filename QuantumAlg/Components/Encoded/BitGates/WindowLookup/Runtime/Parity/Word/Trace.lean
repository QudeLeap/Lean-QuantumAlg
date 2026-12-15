/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Setup
import all QuantumAlg.Components.Classical.TerminalDecode.Trace
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-! # Exact native event trace of the paid little-endian mask and reusable divisors -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace

open Execution ClassicalWorkspace ClassicalRoutines.TerminalDecode ClassicalRoutines.Word
open ClassicalAlgorithms.TerminalDecode

noncomputable section

variable {extra : Nat} {inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (cells : Cells inner (shapes extra))

def seedTrace (services : ClassicalOracleModel) (indices : List (Fin (passes extra))) :
    List (Resource.Event (Model .empty services)) :=
  indices.flatMap (fun i => PowerOfTwo.powerTrace (extra + 3) (Registers.distance i))

lemma seed_events (indices : List (Fin (passes extra)))
    (path : (seed (services := services) cells indices).Path) :
    (seed cells indices).eventTrace path = seedTrace services indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change _ ++ _ = _
    rw [PowerOfTwo.into_events, ih]
    rfl

private lemma seed_length (indices : List (Fin (passes extra))) :
    (seedTrace services indices).length =
      (indices.map (fun i => Registers.distance i + 2)).sum := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change (PowerOfTwo.powerTrace (model := Model .empty services)
      (extra + 3) (Registers.distance i) ++
      seedTrace services rest).length = _
    rw [List.length_append, ih]
    simp [PowerOfTwo.powerTrace, PowerOfTwo.shiftTrace, Nat.add_comm]
    omega

lemma distance_sum (n : Nat) :
    ((List.finRange n).map Registers.distance).sum + 2 = 2 ^ (n + 1) := by
  have sequence : (List.finRange n).map Registers.distance =
      (List.range n).map (fun i => 2 ^ (i + 1)) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [sequence]
  clear sequence
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.pow_succ _ (n + 1)]
    omega

/-- The total over all divisor shifts and two preparation operations per stage. -/
def seedCost (extra : Nat) : Nat := 2 ^ (passes extra + 1) - 2 + 2 * passes extra

lemma seedTrace_length (extra : Nat) :
    (seedTrace (extra := extra) services (List.finRange (passes extra))).length =
      seedCost extra := by
  rw [seed_length, seedCost]
  have eq := distance_sum (passes extra)
  have pair (l : List (Fin (passes extra))) :
      (l.map (fun i => Registers.distance i + 2)).sum =
        (l.map Registers.distance).sum + 2 * l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, List.length_cons]
      omega
  rw [pair, List.length_finRange]
  omega

variable (measured : CInputRef inner (.bits (extra + 3)))
  (path : (setup (services := services) cells measured).Path)

private lemma decoded_events {width : Nat} (source : CInputRef inner (.bits width))
    (target : CWriteRef inner (.unsignedWord width))
    (selected : (into (model := Model .empty services) .littleEndian source target).Path) :
    ∃ values : List Bool, values.length = width ∧
      (into (model := Model .empty services) .littleEndian source target).eventTrace selected =
        bitsTrace width values := by
  unfold into intoFromBitRefs at selected ⊢
  refine ⟨_, ?_, fold_events _ _ selected⟩
  rw [selectedBits_length, List.length_ofFn]

lemma setup_events :
    ∃ selected : List Bool, selected.length = (extra + 3) ∧
      (setup cells measured).eventTrace path =
        bitsTrace (extra + 3) selected ++ seedTrace services (List.finRange (passes extra)) := by
  obtain ⟨values, size, events⟩ := decoded_events (services := services) measured
    (slot cells (maskSlot extra)) path.1
  exact ⟨values, size, congrArg₂ List.append events
    (seed_events cells (List.finRange (passes extra)) path.2)⟩

private lemma bits_length_le (selected : List Bool) :
    selected.length ≤ (bitsTrace (model := Model .empty services) (extra + 3) selected).length := by
  induction selected with
  | nil => exact le_rfl
  | cons b rest ih =>
    change _ ≤ (bitTrace (model := Model .empty services) (extra + 3) b ++
      bitsTrace (model := Model .empty services) (extra + 3) rest).length
    rw [List.length_append, List.length_cons]
    cases b <;> simp only [bitTrace, ite_true, Bool.false_eq_true, ite_false,
      List.length_append, List.length_cons, List.length_nil] <;> omega

lemma setup_length :
    let n := ((setup cells measured).eventTrace path).length
    extra + 3 + seedCost extra ≤ n ∧ n ≤ 2 * (extra + 3) + seedCost extra := by
  obtain ⟨selected, size, events⟩ := setup_events cells measured path
  have lower := bits_length_le (extra := extra) (services := services) selected
  have upper := bitsTrace_length_le (model := Model .empty services) (extra + 3) selected
  dsimp only
  rw [events, List.length_append, seedTrace_length]
  omega

lemma setup_classical (event : Resource.Event (Model .empty services))
    (member : event ∈ (setup cells measured).eventTrace path) :
    ∃ coordinate, event = .classicalOperation coordinate := by
  obtain ⟨selected, _, events⟩ := setup_events cells measured path
  rw [events, List.mem_append] at member
  rcases member with decoded | seeded
  · obtain ⟨part, parts, present⟩ := List.mem_flatten.mp decoded
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp parts
    unfold bitTrace at present
    rcases List.mem_append.mp present with left | right
    · exact ⟨_, List.mem_singleton.mp left⟩
    · cases bit with
      | false => exact (List.not_mem_nil right).elim
      | true => exact ⟨_, List.mem_singleton.mp right⟩
  · obtain ⟨i, _, present⟩ := List.mem_flatMap.mp seeded
    simp only [PowerOfTwo.powerTrace, PowerOfTwo.shiftTrace, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at present
    rcases present with (h | h) | ⟨_, h⟩ <;> exact ⟨_, h⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace
