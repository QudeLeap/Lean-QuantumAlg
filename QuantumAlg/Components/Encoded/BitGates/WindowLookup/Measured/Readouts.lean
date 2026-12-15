/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Core.Algorithm.ClassicalOp.Finite.Bits
import all QuantumAlg.Core.Execution.Store.Ext

/-! # The paid result mask matches the retained measurement cells -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Paid packing preserves each binary outcome and writes its matching mask bit. -/
lemma resultPackOp_bit (output : Fin width → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits width)) (store : Store ctx) (index : Fin width) :
    let packed := store.applyOp (resultPackOp output mask)
    ((packed.read (.storage mask.toCStorageRef)).bitGet index).toBool =
      decide ((packed.read (.storage (output index).toCStorageRef)).toFin = 1) := by
  have distinct : mask.key ≠ (output index).key := by
    intro same
    have shapes := CStorageRef.storageRef_shape_eq_of_key
      mask.toCStorageRef (output index).toCStorageRef same
    cases shapes
  have written : (store.applyOp (resultPackOp output mask)).read
      (.storage mask.toCStorageRef) =
        (resultPackOp output mask).eval (store.read (resultInput output)) :=
    Store.read_applyOp_output store (resultPackOp output mask)
  have retained : (store.applyOp (resultPackOp output mask)).read
      (.storage (output index).toCStorageRef) =
        store.read (.storage (output index).toCStorageRef) :=
    Store.read_write_other store mask (output index).toCStorageRef _ distinct
  dsimp only
  rw [written, retained]
  change (((ClassicalOp.packFiniteBits width ctx (resultInput output) mask).eval
    (store.read (resultInput output))).bitGet index).toBool = _
  rw [ClassicalOp.eval_packFiniteBits_bit]
  change decide ((store.read (.storage (output index).toCStorageRef)).toFin.val = 1) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun equal => Fin.ext equal, fun equal => congrArg Fin.val equal⟩

end

end QuantumAlg.EncodedBit.WindowLookup
