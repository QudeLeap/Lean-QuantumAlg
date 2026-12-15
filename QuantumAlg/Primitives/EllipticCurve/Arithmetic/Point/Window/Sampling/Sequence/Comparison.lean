/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range

/-! # Compare the complete outputs of two actual window schedules -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {totalBits : Nat} (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment)

/-- The two computations retain the same output state through every scheduled occurrence. -/
lemma sequenceCode_sameStore (first second : WindowIndex totalBits → WindowCircuit ctx operations
  services)
    (same : ∀ index, Circuit.SameOutcomes environment (left := first index) (right := second index)
      (fun _ => ()) (fun _ => ())) (indices : List (WindowIndex totalBits)) :
    Circuit.SameOutcomes environment (left := sequenceCode first indices) (right :=
      sequenceCode second indices)
      (fun _ => ()) (fun _ => ()) := by
  induction indices with
  | nil => exact Circuit.SameOutcomes.reflStore environment _
  | cons head tail ih => exact Circuit.SameOutcomes.seqStore environment (same head) ih

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
