/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Resources.NonGate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program

/-! # Both actual sparse calls pay the direct reset and two masks -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Call.Sparse.Parameters

noncomputable section

open Execution EncodedBit
open AlgorithmGate (NonGateBound)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (physical : Parameters params capacity ctx)

private lemma native_bound (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    NonGateBound (physical.native (services := services) program) 0 :=
  NonGateBound.pure _

lemma code_nonGate (kind : Kind) :
    NonGateBound (physical.code (services := services) kind)
      (resetFeedbackPool services capacity) :=
  Call.code_nonGate physical.frame physical.children physical.stream physical.width
    physical.widthBound (native_bound physical _) (native_bound physical _)
    (native_bound physical _) (fun _ => native_bound physical _)
    (fun _ => native_bound physical _) (fun _ => native_bound physical _) kind

end

end Call.Sparse.Parameters
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
