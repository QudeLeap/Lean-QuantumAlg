/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Carry
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Placement

/-!
# Actual fixed placement of the paid HRS carry on its original borrowed high-word systems

The original carry full placement supplies every native address. All
source selectors remain structural indices; public fixed zero ports
need no fabricated narrower word reference or nonexistent high-bit read.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldPorts

noncomputable section

open Execution EncodedBit GateSpec BinaryLabelEncoding MAU.Addition.HRS

/-- The exact original carry mapping, retaining the original extra high-word complement. -/
def placeCarry (low extra : Nat) (gates : List (GateSpec (carryEncoding low))) :
    List (GateSpec (bridgeEncoding low ((low - 2) + extra))) :=
  ((gates.map (GateSpec.prodLeft (finIdentity extra))).map
    (carryFullPlacement low extra).placeGate)

lemma placeCarry_append (low extra : Nat) (first second : List (GateSpec (carryEncoding low))) :
    placeCarry low extra (first ++ second) =
      placeCarry low extra first ++ placeCarry low extra second := by
  simp only [placeCarry, List.map_append]

/-- All original carry selectors keep their actual native word under the original placement. -/
def placedCarryChunks (low extra : Nat) {sourceCount : Nat}
    (ports : Fin low → Port sourceCount) :
    List (StoredNative.Chunk (bridgeEncoding low ((low - 2) + extra)) sourceCount) :=
  transform (placeCarry low extra) (carryChunks low ports)

/-- The selected actual placed word is literally the original borrowed-carry word. -/
lemma placedCarry_word (low extra : Nat) {sourceCount : Nat}
    (ports : Fin low → Port sourceCount) {ctx : RuntimeCtx .quantum}
    (inputs : Fin sourceCount → CInputRef ctx .bit) (store : Store ctx)
    (constant : Fin (2 ^ low))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val) :
    StoredNative.word inputs (placedCarryChunks low extra ports) store =
      placedCarryGates low extra constant := by
  rw [placedCarryChunks, word_transform _ rfl (placeCarry_append low extra),
    carry_word low ports inputs store constant consistent]
  rfl

end

end Inversion.Runtime.FoldPorts

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
