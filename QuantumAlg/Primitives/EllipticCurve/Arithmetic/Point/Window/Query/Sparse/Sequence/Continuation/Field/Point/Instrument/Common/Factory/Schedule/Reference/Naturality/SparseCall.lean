/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Call
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program

/-! # Reference naturality of both actual sparse arithmetic calls

Each fixed sparse child is its original native construction on the same complete
physical bank. Those real children internally supply every covariance law used
by the original shared call, including its actual measured numerator reset,
paid full-mask phase, fresh reverse and final swap
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Parameters

noncomputable section

open Execution EncodedBit

/-- Both original sparse call kinds supply every actual native child law internally. -/
private lemma code_reference_natural {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Parameters params capacity ctx)
    {services : ClassicalOracleModel} (kind : Kind)
    (environment : (Control.model services).Environment) :
    ReferenceNatural (physical.code kind) environment := by
  have nativeNatural (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
      ReferenceNatural (physical.native program) environment :=
    unitary_reference_natural
      (StoredPhase.nativeAt (QubitLayout.canonical _) physical.sameWires program) environment
  exact Call.code_reference_natural physical.frame physical.children physical.stream
    physical.width physical.widthBound kind environment
    (nativeNatural physical.normalProgram) (nativeNatural physical.forwardProgram)
    (nativeNatural physical.backwardProgram) (fun selected => nativeNatural
      (physical.saveProgram selected)) (fun selected => nativeNatural
        (physical.phaseProgram selected)) (fun selected => nativeNatural
          (physical.phaseReverseProgram selected))

end

end Parameters
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
