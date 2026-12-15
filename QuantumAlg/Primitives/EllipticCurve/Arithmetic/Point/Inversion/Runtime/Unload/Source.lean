/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Source
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Output.PortProgram

/-!
# Actual paid original-p unloading of the full terminal Work1 word

The terminal word is reverse_m(p) followed by the three literal bits 001.
Each high numeric position reads the corresponding real original UInt C
source bit; the source index is formed in Fin C before its structural
reversal. Full Work2 orientation uses the original actual
SWAP list, not a free wire or value permutation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.UnloadSource

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec
open MAU.Inversion MAU.Inversion.SharedEEA NumberTheory.SharedEEA

private lemma terminal_reverse_index (width index : Nat) (high : 3 ≤ index) :
    width - 1 - (index - 3) = width + 2 - index := by
  omega

private lemma terminal_positions {width : Nat} (index : Fin (width + 3))
    (high : 3 ≤ index.val) : index.val - 3 < width ∧ width + 2 - index.val < width := by
  have bound := index.isLt
  omega

private lemma marker_bit (n : Nat) (low : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

/-- The original terminal constant exposes reversed p bits above its exact literal 001 tail. -/
lemma terminal_bit (modulus : Nat) (index : Fin (modulus.size + 3)) :
    (TerminalPadding.terminalWord modulus).getLsbD index.val =
      if index.val < 3 then decide (index.val = 0)
      else modulus.testBit (modulus.size + 2 - index.val) := by
  unfold TerminalPadding.terminalWord WordPacking.packWork2 TerminalPadding.terminalPayload
  rw [BitVec.getLsbD_append]
  by_cases low : index.val < 3
  · rw [ite_eq_left low, ite_eq_left low]
    rcases marker_bit index.val low with same | same | same <;> simp [same]
  · rw [ite_eq_right low, ite_eq_right low, BitVec.getLsbD_reverse,
      BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNatLT]
    have within := (terminal_positions index (Nat.le_of_not_gt low)).1
    have same := terminal_reverse_index modulus.size index.val (Nat.le_of_not_gt low)
    simp only [within, decide_true, Bool.true_and, same]

section
variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width capacity : Nat} (within : width ≤ capacity) (index : Fin (width + 3))

private def unloadChunkWithArm {width capacity : Nat} (within : width ≤ capacity)
    (index : Fin (width + 3)) (arm : List (GateSpec encoding)) :
    StoredNative.Chunk encoding capacity :=
  if high : 3 ≤ index.val then
    ⟨some ⟨width + 2 - index.val, Nat.lt_of_lt_of_le (terminal_positions index high).2 within⟩, arm⟩
  else ⟨none, if index.val = 0 then arm else []⟩

private lemma unload_arm_length (gate : GateSpec encoding) :
    (unloadChunkWithArm within index [gate]).gates.length ≤ 1 := by
  unfold unloadChunkWithArm
  split_ifs <;> simp

private lemma selected_unload_arm {ctx : RuntimeCtx .quantum} (gate : GateSpec encoding)
    (inputs : Fin capacity → CInputRef ctx .bit) (store : Store ctx) (value : Nat → Bool)
    (reads : ∀ i, (store.read (inputs i)).toBool = value i.val) :
    StoredNative.selected inputs (unloadChunkWithArm within index [gate]) store =
      if (if index.val < 3 then decide (index.val = 0) else value (width + 2 - index.val))
        then [gate] else [] := by
  unfold unloadChunkWithArm
  by_cases high : 3 ≤ index.val
  · simp only [dite_eq_left high, StoredNative.selected, ite_eq_right (Nat.not_lt.mpr high)]
    rw [reads]
  · simp only [dite_eq_right high, StoredNative.selected, ite_eq_left (Nat.lt_of_not_le high)]
    by_cases marker : index.val = 0 <;> simp [marker]

end

/-- One real reversed-p source copy, or the exact unconditional terminal marker/zero tail arm. -/
def chunk {width capacity : Nat} (within : width ≤ capacity) (index : Fin (width + 3)) :
    StoredNative.Chunk (SharedEEA.encoding width) capacity :=
  unloadChunkWithArm within index [.x (firstWordBit width index.rev)]

/-- Every original full word position retains its own fixed actual selector and native address. -/
def chunks {width capacity : Nat} (within : width ≤ capacity) :
    List (StoredNative.Chunk (SharedEEA.encoding width) capacity) :=
  (List.ofFn fun index : Fin (width + 3) => index).map (chunk within)

/-- Real original-p reads choose literally the original complete terminal unloading native word. -/
lemma word_original (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    {ctx : RuntimeCtx .quantum} (inputs : Fin capacity → CInputRef ctx .bit)
    (store : Store ctx)
    (reads : ∀ index, (store.read (inputs index)).toBool = modulus.testBit index.val) :
    StoredNative.word inputs (chunks within) store = OutputPortProgram.unloadGates modulus := by
  change _ =
    ((List.ofFn fun bit : Fin (modulus.size + 3) => bit).filter fun bit =>
      (TerminalPadding.terminalWord modulus).getLsbD bit.val).map
        (fun bit => GateSpec.x (firstWordBit modulus.size bit.rev))
  rw [Runtime.filter_map_as_flatMap]
  simp only [StoredNative.word, chunks, List.flatMap_map]
  apply List.flatMap_congr
  intro index _present
  rw [terminal_bit]
  exact selected_unload_arm within index (.x (firstWordBit modulus.size index.rev)) inputs store
    (Nat.testBit modulus) reads

/-- The actual original output program has its real full Work2 SWAP word before paid unloading. -/
def outputChunks {width capacity : Nat} (within : width ≤ capacity) :
    List (StoredNative.Chunk (SharedEEA.encoding width) capacity) :=
  [⟨none, OutputPortProgram.orientationGates width⟩] ++ chunks within

end

end Inversion.Runtime.UnloadSource

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
