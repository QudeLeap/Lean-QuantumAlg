/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Native
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics

/-!
# The unique charged ambient loader on the independent actual point modulus word

The common bit-copy implementation lives below arithmetic backends. This thin
specialization supplies only the independent paid runtime p-word lens. Every
original point bit and the remaining runtime workspace stay in the ambient
frame. No old point payload is treated as an unallocated fourth word.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeInput

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus

/-- The independent real modulus bit in the actual workspace prefix. -/
def modulusBit (w capacity : Nat) (index : Fin (w + 1)) :
    EncodedBit (RuntimeWorkspace.prefixEncoding w capacity) :=
  prodLeftBit (RuntimeWorkspace.encoding w) (Frame.encoding capacity)
    (prodLeftBit (finIdentity (w + 1))
      (.prod RuntimeWorkspace.flagsEncoding
        (.prod (finIdentity w) (Bank.historyEncoding (w + 1) w)))
      (finIdentityBit (w + 1) (WireAddress.littleEndianWire index)))

/-- The same actual full modulus word, independent of all three point payloads. -/
def modulusWord (w capacity : Nat) :
    EncodedBit.Word (RuntimeWorkspace.prefixEncoding w capacity) (w + 1) :=
  ⟨modulusBit w capacity⟩

lemma modulusBit_get (w capacity : Nat) (index : Fin (w + 1))
    (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    (modulusBit w capacity index).get state = state.1.1.val.testBit index.val := by
  change state.1.1.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

lemma modulusBit_wire (w capacity : Nat) (index : Fin (w + 1)) :
    (modulusBit w capacity index).wire.val = w - index.val := rfl

lemma modulusWord_distinct (w capacity : Nat) :
    Function.Injective (fun index => ((modulusWord w capacity).bit index).wire) := by
  intro first second same
  change (modulusBit w capacity first).wire = (modulusBit w capacity second).wire at same
  apply Fin.ext
  have values := congrArg Fin.val same
  rw [modulusBit_wire, modulusBit_wire] at values
  have firstBound := first.isLt
  have secondBound := second.isLt
  omega

/-- Every other actual workspace coordinate and every point coordinate is retained. -/
lemma full_load_retained (w capacity : Nat) (constant : Fin (2 ^ (w + 1)))
    (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    let out := stepList (StoredWordInput.loadGateList (modulusWord w capacity) constant
      (List.finRange (w + 1))) state
    (out.1.2, out.2) = (state.1.2, state.2) := by
  dsimp only
  rw [StoredWordInput.full_loadGateList]
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
    (project := fun value : RuntimeWorkspace.Data w × Frame.Raw capacity =>
      (value.1.2, value.2))
  intro gate present
  rw [EncodedBit.Word.xorConstantGates] at present
  obtain ⟨index, _member, rfl⟩ := List.mem_map.mp present
  intro value
  rfl

/-- The real independent zero p-word becomes the original classical source word exactly. -/
lemma full_load_zero (w capacity : Nat) (constant : Fin (2 ^ (w + 1)))
    (rest : RuntimeWorkspace.Flags × (Word w × Bank.History (w + 1) w))
    (point : Frame.Raw capacity) :
    stepList (StoredWordInput.loadGateList (modulusWord w capacity) constant
        (List.finRange (w + 1))) ((0, rest), point) = ((constant, rest), point) := by
  let out := stepList (StoredWordInput.loadGateList (modulusWord w capacity) constant
    (List.finRange (w + 1))) ((0, rest), point)
  have first : out.1.1 = constant := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    have actual := StoredWordInput.full_load_get (modulusWord w capacity) constant index
      (modulusWord_distinct w capacity) ((0, rest), point)
    change (modulusBit w capacity index).get out =
      ((modulusBit w capacity index).get ((0, rest), point) ^^
        constant.val.testBit index.val) at actual
    rw [modulusBit_get, modulusBit_get] at actual
    simpa only [Fin.val_zero, Nat.zero_testBit, Bool.false_xor] using actual
  have retained := full_load_retained w capacity constant ((0, rest), point)
  change (out.1.2, out.2) = (rest, point) at retained
  simp only [Prod.mk.injEq] at retained
  change out = ((constant, rest), point)
  apply Prod.ext
  · apply Prod.ext
    · exact first
    · exact retained.1
  · exact retained.2

variable {w capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout (RuntimeWorkspace.prefixEncoding w capacity).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (input : CInputRef ctx (.unsignedWord (w + 1))) (scratch : CWriteRef ctx .bit)

/-- Thin binding of the sole actual paid bit-copy and fixed-arm implementation. -/
def code : Circuit (StoredWordInput.model services) ctx ctx :=
  StoredWordInput.code physical sameWires (modulusWord w capacity) input scratch

/-- Both explicit scratch clears and all w+1 source-bit copies are charged. -/
lemma code_classical_weight
    (path : (code (services := services) physical sameWires input scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code physical sameWires input scratch).resourcePool path) = w + 3 := by
  exact StoredWordInput.code_classical_weight physical sameWires
    (modulusWord w capacity) input scratch path

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeInput
