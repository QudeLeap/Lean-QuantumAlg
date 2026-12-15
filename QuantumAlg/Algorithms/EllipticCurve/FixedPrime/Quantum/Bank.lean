/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.NativeResources

/-! # Window tables, feedback storage and the six charged queries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open Query.Sparse.Sequence

noncomputable section

variable {p : Arithmetic.Sparse.Parameters} {w rows high low : Nat}
  {ctx : RuntimeCtx .quantum} {r : Rates} (ok : Certified p w r)
  (data : BankScopeProgramData p w rows high low ctx)
  (services : ClassicalOracleModel) (spec : ModulusSpec w)

include ok spec in
lemma bank_gate_bound (c : AlgorithmGate.Coordinate) :
    let code := data.bankWithScopedQueries services (Reflection.Sparse.fastProgram p data.within)
    ∀ path : code.Path, ResourcePool.count (model := StoredWordInput.model services)
      (.gate c) (code.resourcePool path) ≤ r.gateLimit w high low c :=
  data.bankWithScopedQueries_gateCount_le services (Reflection.Sparse.fastProgram p data.within)
    spec c (limit := r.gateLimit w high low c)
    (fun table feedback => gate_limit ok (bankColumnData data table feedback)
      (bank_column_width data table feedback) services c)

include ok spec in
lemma bank_time_bound :
    let code := data.bankWithScopedQueries services (Reflection.Sparse.fastProgram p data.within)
    ∀ path : code.Path, code.quantumTime path ≤ r.timeLimit w high low :=
  data.bankWithScopedQueries_quantumTime_le services (Reflection.Sparse.fastProgram p data.within)
    spec (limit := r.timeLimit w high low)
    (fun table feedback => time_limit ok (bankColumnData data table feedback)
      (bank_column_width data table feedback))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
