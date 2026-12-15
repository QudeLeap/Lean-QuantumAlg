/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Reflection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence

/-! # The scoped queries in the common P-256 window chronology -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Query.Sparse.Sequence

noncomputable section

private def p256ScopedReflection : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Arithmetic.Point.Window.encoding 256).width).toQuantum :=
  SparseInstance.reflectionProgram

/-- Execute the original scoped bank between the reset and inverse at the same retained cut. -/
private def p256ScopedWindowAt (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (index : Arithmetic.Point.Window.Sampling.WindowIndex 260) :
    Circuit (StoredWordInput.model services) (Retained base empty) (Retained base empty) :=
  scopedFirstStep base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection index

/-- Select the exact original retained cut at one of the 34 chronological positions. -/
private def p256ScopedWindow (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (position : Fin 34) :
    Circuit (StoredWordInput.model services) (Retained base empty) (Retained base empty) :=
  p256ScopedWindowAt base empty services (commonIndex position)

/-- Run the fixed 34-row schedule using the same prepared bank and retained result cells. -/
private def p256ScopedWindows (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) (Retained base empty) (Retained base empty) :=
  scopedMeasuredWindows base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection

/-- Prepare from the common borrowed input and execute the scoped P-256 windows. -/
private def p256ScopedPreparedWindows (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256)) :
    Circuit (StoredWordInput.model services) base (Retained base empty) :=
  scopedPreparedWindows base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection input

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
