/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Around
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Output.Correction.Gates

/-!
# Actual paid output correction on the complete original Work2 orientation

The original correction is flag X, the Iter-controlled negative-plus
reflection, then flag X. Its own complete Work2 physical reversal precedes
external N lowering, the original Normal/Reuse orientation, and intrinsic
width injection. Every negative-plus execution keeps four fresh paid
classical operations and the actual copy/clear records.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.OutputCode

noncomputable section

open Execution EncodedBit GateSpec FoldPorts ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA

variable {w width : Nat}

/-- The original full Work2 correction orientation is applied before any larger-frame injection. -/
def sourceWord (width : Nat)
    (gates : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    List (GateSpec (SharedEEA.encoding width)) :=
  (FoldComparisonPlacement.placeGates width gates).map
    (OutputOrientation.placement width).placeGate

/-- Keep original output addresses, full real N control and genuine Normal or Reuse geometry. -/
def word (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (gates : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  match role with
  | .normal => Runtime.bankWord within (sourceWord width gates)
  | .reuse => Reuse.bankWord within (sourceWord width gates)

/-- Every stored arm receives its complete output geometry before native reversal or compilation. -/
def chunks (role : FoldPlacement.Role) (within : width ≤ w + 1) (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3))) :=
  let placed := transform (word role within) body
  if backwards then StoredNative.reverseChunks placed else placed

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Real no-allocation paid reads run the already stored fully oriented native arms. -/
def nativeCode (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3))) :
    Circuit (StoredBits.model services) ctx ctx false :=
  StoredNative.code (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (FoldHalf.inputs (readWord refs.plus)) scratch (chunks role within backwards body)

/-- Both native flag operations remain present, including their original external N lowering. -/
def flagCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  nativeCode role within sameWires refs scratch backwards FoldCode.flagBody

/-- The actual complete internal reflection runs between fresh mutate and restore operations. -/
def reflectionCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  Constants.Negative.aroundCode (model := StoredBits.model services) refs.plus
    (nativeCode role within sameWires refs scratch backwards (FoldCode.reflectionBody within))

/-- The complete original X, paid negative-plus reflection, X correction chronology. -/
def forward : Circuit (StoredBits.model services) ctx ctx false :=
  .seq (flagCode role within sameWires refs scratch false)
    (.seq (reflectionCode role within sameWires refs scratch false)
      (flagCode role within sameWires refs scratch false))

/-- Fresh paid reverse retains forward classical time and reverses the full native words. -/
def backward : Circuit (StoredBits.model services) ctx ctx false :=
  .seq (flagCode role within sameWires refs scratch true)
    (.seq (reflectionCode role within sameWires refs scratch true)
      (flagCode role within sameWires refs scratch true))

end

end Inversion.Runtime.OutputCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
