/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Unload.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Body

/-!
# Actual complete fixed-width runtime EEA program construction

Each child is fixed by a public arm index and the public old capacity.
Original p is read through the actual supplied UInt C reference. Main
modulus loading precedes Fold, the current-divisor-length writer, the
paired cycles and complete retained-clock decoder, output correction, and
the real output SWAP/unload.
The original Normal and complete Reuse layouts remain distinct.

Every reverse phase uses fresh reads and classical mutation/restore
operations. Only the pure native paired core uses its native adjoint;
no hybrid Circuit or classical history is daggered. Zero/one arm cores
have the original actual total identity construction.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA

variable {w width : Nat}

/-- Lower every original source instruction through the whole chosen public caller role. -/
def placed (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :=
  match role with
  | .normal => Runtime.bankChunks within body
  | .reuse => Reuse.placeChunks within body

/-- Fresh reverse selection follows complete native lowering and retains forward classical time. -/
def directed (role : FoldPlacement.Role) (within : width ≤ w + 1) (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :=
  let actual := placed role within body
  if backwards then StoredNative.reverseChunks actual else actual

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Actual no-allocation source reads and clears execute the same original fully placed words. -/
def sourceCode (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :
    Circuit (StoredBits.model services) ctx ctx false :=
  StoredNative.code (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
    (directed role within backwards body)

/-- Exactly the original main modulus load, separated from the later current-length writer. -/
def mainCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  sourceCode role within sameWires refs scratch backwards (Runtime.sourceLoadChunks within)

/-- The original width-only quantum writer follows the complete actual Fold. -/
def lengthCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  sourceCode role within sameWires refs scratch backwards
    [⟨none, InitialLengthWrite.gates width⟩]

/-- Actual full Work2 SWAP instructions precede the genuine original-p terminal unload reads. -/
def unloadCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  sourceCode role within sameWires refs scratch backwards (UnloadSource.outputChunks within)

/-- The complete paired cycles and retained-clock decoder precede the output correction. -/
def coreCode (backwards : Bool) : Circuit (StoredBits.model services) ctx ctx false :=
  let native := match role with
    | .normal => Runtime.normalBody within
    | .reuse => Runtime.reuseBody within
  let actual := if backwards then native.dagger (AlgorithmGate.oracleFreeAdjoints .empty)
    else native
  Circuit.unitary (ctx := ctx) (operations := BitWord.model) (classicalOracles := services)
    (allowAllocation := false)
    (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires actual)

/-- The complete original per-call chronology, with one actual main modulus load. -/
def forward : Circuit (StoredBits.model services) ctx ctx false :=
  .seq (mainCode role within sameWires refs scratch false)
    (.seq (FoldCode.forward role within sameWires refs scratch)
      (.seq (lengthCode role within sameWires refs scratch false)
        (.seq (coreCode role within sameWires false)
          (.seq (OutputCode.forward role within sameWires refs scratch)
            (unloadCode role within sameWires refs scratch false)))))

/-- Fresh paid reverse retains all classical results and the exact reversed native chronology. -/
def backward : Circuit (StoredBits.model services) ctx ctx false :=
  .seq (unloadCode role within sameWires refs scratch true)
    (.seq (OutputCode.backward role within sameWires refs scratch)
      (.seq (coreCode role within sameWires true)
        (.seq (lengthCode role within sameWires refs scratch true)
          (.seq (FoldCode.backward role within sameWires refs scratch)
            (mainCode role within sameWires refs scratch true)))))

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
