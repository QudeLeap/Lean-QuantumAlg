/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Stages
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Semantics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Semantics

/-!
# Actual six-stage whole-program records and chronological operators

Every stage receives the actual Store returned by its predecessor. The
native core has its real unit path; every hybrid stage keeps its complete
new classical record. Both directions interpret the existing fixed AST.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Complete actual main, Fold, length, core, output and unload records in forward order. -/
def forwardRecord (store : Store ctx) :
    Store ctx × (forward (services := services) role within sameWires refs scratch).Path :=
  let main := sourceRecord (services := services) role within sameWires refs scratch false
    (Runtime.sourceLoadChunks within) store
  let fold := FoldCode.forwardRecord (services := services)
    role within sameWires refs scratch main.1
  let length := sourceRecord (services := services) role within sameWires refs scratch false
    [⟨none, InitialLengthWrite.gates width⟩] fold.1
  let core := coreRecord (services := services) role within sameWires false length.1
  let output := OutputCode.forwardRecord (services := services)
    role within sameWires refs scratch core.1
  let unload := sourceRecord (services := services) role within sameWires refs scratch false
    (UnloadSource.outputChunks within) output.1
  (unload.1, (main.2, (fold.2, (length.2, (core.2, (output.2, unload.2))))))

/-- All six actual forward actions read their true chronological input Stores. -/
def forwardOperator (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  let main := sourceRecord (services := services) role within sameWires refs scratch false
    (Runtime.sourceLoadChunks within) store
  let fold := FoldCode.forwardRecord (services := services)
    role within sameWires refs scratch main.1
  let length := sourceRecord (services := services) role within sameWires refs scratch false
    [⟨none, InitialLengthWrite.gates width⟩] fold.1
  let core := coreRecord (services := services) role within sameWires false length.1
  let output := OutputCode.forwardRecord (services := services)
    role within sameWires refs scratch core.1
  sourceOperator (services := services) role within sameWires refs scratch false
      (UnloadSource.outputChunks within) output.1 environment *
    OutputCode.forwardOperator (services := services)
      role within sameWires refs scratch core.1 environment *
    coreOperator role within sameWires false environment *
    sourceOperator (services := services) role within sameWires refs scratch false
      [⟨none, InitialLengthWrite.gates width⟩] fold.1 environment *
    FoldCode.forwardOperator (services := services)
      role within sameWires refs scratch main.1 environment *
    sourceOperator (services := services) role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within) store environment

/-- Fresh unload, output, core, length, Fold and main records retain forward classical time. -/
def backwardRecord (store : Store ctx) :
    Store ctx × (backward (services := services) role within sameWires refs scratch).Path :=
  let unload := sourceRecord (services := services) role within sameWires refs scratch true
    (UnloadSource.outputChunks within) store
  let output := OutputCode.backwardRecord (services := services)
    role within sameWires refs scratch unload.1
  let core := coreRecord (services := services) role within sameWires true output.1
  let length := sourceRecord (services := services) role within sameWires refs scratch true
    [⟨none, InitialLengthWrite.gates width⟩] core.1
  let fold := FoldCode.backwardRecord (services := services)
    role within sameWires refs scratch length.1
  let main := sourceRecord (services := services) role within sameWires refs scratch true
    (Runtime.sourceLoadChunks within) fold.1
  (main.1, (unload.2, (output.2, (core.2, (length.2, (fold.2, main.2))))))

/-- The actual fresh backward action composes its own newly generated intermediate Stores. -/
def backwardOperator (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  let unload := sourceRecord (services := services) role within sameWires refs scratch true
    (UnloadSource.outputChunks within) store
  let output := OutputCode.backwardRecord (services := services)
    role within sameWires refs scratch unload.1
  let core := coreRecord (services := services) role within sameWires true output.1
  let length := sourceRecord (services := services) role within sameWires refs scratch true
    [⟨none, InitialLengthWrite.gates width⟩] core.1
  let fold := FoldCode.backwardRecord (services := services)
    role within sameWires refs scratch length.1
  sourceOperator (services := services) role within sameWires refs scratch true
      (Runtime.sourceLoadChunks within) fold.1 environment *
    FoldCode.backwardOperator (services := services)
      role within sameWires refs scratch length.1 environment *
    sourceOperator (services := services) role within sameWires refs scratch true
      [⟨none, InitialLengthWrite.gates width⟩] core.1 environment *
    coreOperator role within sameWires true environment *
    OutputCode.backwardOperator (services := services)
      role within sameWires refs scratch unload.1 environment *
    sourceOperator (services := services) role within sameWires refs scratch true
      (UnloadSource.outputChunks within) store environment

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
