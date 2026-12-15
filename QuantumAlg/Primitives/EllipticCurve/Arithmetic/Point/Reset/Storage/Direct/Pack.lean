/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Correction
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.NativeMask
import all QuantumAlg.Core.Algorithm.ClassicalOp.Finite.Bits
import all QuantumAlg.Core.Execution.Store

/-!
# Actual packed bits and unchanged independent binary outcomes

The paid packing instruction writes the original mask destination. Each
original finite-two outcome survives that write at its actual key and role.
Consequently direct parallel control has the same exact native mask as the
packed word, for every Store and every high outcome value.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask

noncomputable section

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The actual nominal pack writes only the frame's original packed-mask destination. -/
def packStore (frame : ResultFrame ctx width) (store : Store ctx) : Store ctx :=
  store.applyOp (resultPackOp frame.output frame.mask)

/-- Every independent outcome retains its complete original finite value after paid packing. -/
lemma packStore_readOutcome (frame : ResultFrame ctx width) (store : Store ctx)
    (index : Fin width) :
    (frame.packStore store).read (.storage (frame.output index).toCStorageRef) =
      store.read (.storage (frame.output index).toCStorageRef) :=
  Store.read_write_other store frame.mask (frame.output index).toCStorageRef _
    (Ne.symm (frame.outsideMask index))

/-- Every packed bit equals the actual corresponding finite outcome after the same write. -/
lemma packStore_bit (frame : ResultFrame ctx width) (store : Store ctx) (index : Fin width) :
    (((frame.packStore store).read (.storage frame.mask.toCStorageRef)).bitGet index).toBool =
      frame.outcomeBits (frame.packStore store) index := by
  have packed : (store.applyOp (resultPackOp frame.output frame.mask)).read
      (.storage frame.mask.toCStorageRef) =
      (resultPackOp frame.output frame.mask).eval (store.read (resultInput frame.output)) :=
    Store.read_applyOp_output store (resultPackOp frame.output frame.mask)
  change (((store.applyOp (resultPackOp frame.output frame.mask)).read
    (.storage frame.mask.toCStorageRef)).bitGet index).toBool = _
  rw [packed]
  change (((ClassicalOp.packFiniteBits width ctx (resultInput frame.output) frame.mask).eval
    (store.read (resultInput frame.output))).bitGet index).toBool = _
  rw [ClassicalOp.eval_packFiniteBits_bit]
  unfold outcomeBits
  rw [packStore_readOutcome]
  change decide ((store.read (.storage (frame.output index).toCStorageRef)).toFin.val = 1) =
    decide ((store.read (.storage (frame.output index).toCStorageRef)).toFin = 1)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun equal => Fin.ext equal, fun equal => congrArg Fin.val equal⟩

/-- Direct outcome control and the stored packed-word program have the same full matrix
and phase. -/
lemma packedCorrection_matrix {Data : Type} {encoding : BinaryLabelEncoding Data}
    (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    (oracles : OracleModel) (environment : oracles.Interpretation) (store : Store ctx) :
    owned.nativeMaskOperator environment (frame.outcomeBits (frame.packStore store)) =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordXProgram physical oracles word distinct
          (resultConstant ((frame.packStore store).read
            (.storage frame.mask.toCStorageRef))))).matrix environment := by
  rw [wordXProgram_resultConstant_nativeMaskOperator physical sameWires word distinct
    owned sameTargets oracles environment]
  apply congrArg (owned.nativeMaskOperator environment)
  funext index
  exact (frame.packStore_bit store index).symm

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
