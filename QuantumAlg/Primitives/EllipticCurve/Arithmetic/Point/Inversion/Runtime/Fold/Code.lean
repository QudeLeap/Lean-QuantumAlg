/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Reflection

/-!
# Actual fixed full-bank Fold forward and fresh-read reverse programs

The original chronological blocks are the extended negative half offset,
restoring positive half offset, comparison flag X, Fold flag X, and the
Iter-controlled negative-plus reflection. Both adjacent X instructions
remain present. The two genuine common-width constant cells are supplied
by the separately paid outer preparation and remain live throughout.

Reverse runs the full native phases in reverse order and reverses their
actual fully lowered instructions. Each negative phase performs fresh
forward decrement/complement and complement/increment operations around
fresh actual source copies and scratch clears. Classical records are
never daggered. These constructors take only public widths and real refs.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec BinaryLabelEncoding ClassicalRoutines.CounterDispatch

variable {w width : Nat}

/-- The actual full extended negative-half body, including the literal zero extra bit. -/
def halfBody (within : width ≤ w + 1) :=
  FoldHalf.chunks (width + 3) ((w + 1) + 3) (Nat.add_le_add_right within 3)

/-- Original flag-preserving positive half restoration from the same real common cell. -/
def lowBody (within : width ≤ w + 1) :=
  FoldLow.lowChunks (Nat.add_le_add_right within 3)

/-- Each original flag X is an actual retained native slot, including its coherent N lowering. -/
def flagBody :
    List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)) :=
  [⟨none, [.x (MAU.Addition.Gidney.flagBit (width + 3))]⟩]

/-- Actual internal Iter lowering precedes external N and full Normal/Reuse physical placement. -/
def reflectionBody (within : width ≤ w + 1) :=
  FoldReflection.chunks (Nat.add_le_add_right within 3) (by omega : 3 ≤ width + 3)

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Reverse only the actual fully lowered native instructions, retaining fresh paid source reads. -/
def nativeChunks (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3))) :=
  let placed := FoldPlacement.chunks role within body
  if backwards then StoredNative.reverseChunks placed else placed

/-- Actual supplied-scratch compilation on the complete runtime bank carrier. -/
def nativeCode (backwards : Bool) (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3))) :
    Circuit (StoredBits.model services) ctx ctx false :=
  StoredNative.code (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (FoldHalf.inputs source) scratch (nativeChunks role within backwards body)

/-- Both true mutate outputs and both fresh restore outputs stay on the actual half perimeter. -/
def halfCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  Constants.Negative.aroundCode (model := StoredBits.model services) refs.half
    (nativeCode role within sameWires scratch backwards (readWord refs.half) (halfBody within))

/-- The positive half offset follows the genuine restoring operations on the same typed cell. -/
def lowCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  nativeCode role within sameWires scratch backwards (readWord refs.half) (lowBody within)

/-- The pure native X phase keeps the complete supplied bank and the original control lowering. -/
def flagCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  nativeCode role within sameWires scratch backwards (readWord refs.half) flagBody

/-- A fresh paid negative-plus perimeter surrounds the complete internally controlled reflection. -/
def reflectionCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  Constants.Negative.aroundCode (model := StoredBits.model services) refs.plus
    (nativeCode role within sameWires scratch backwards (readWord refs.plus)
      (reflectionBody within))

/-- The literal original Fold chronology, with all eight new classical mutate/restore operations. -/
def forward : Circuit (StoredBits.model services) ctx ctx false :=
  .seq (halfCode role within sameWires refs scratch false)
    (.seq (lowCode role within sameWires refs scratch false)
      (.seq (flagCode role within sameWires refs scratch false)
        (.seq (flagCode role within sameWires refs scratch false)
          (reflectionCode role within sameWires refs scratch false))))

/-- Actual fresh paid reverse chronology; every history record is produced in forward time. -/
def backward : Circuit (StoredBits.model services) ctx ctx false :=
  .seq (reflectionCode role within sameWires refs scratch true)
    (.seq (flagCode role within sameWires refs scratch true)
      (.seq (flagCode role within sameWires refs scratch true)
        (.seq (lowCode role within sameWires refs scratch true)
          (halfCode role within sameWires refs scratch true))))

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
