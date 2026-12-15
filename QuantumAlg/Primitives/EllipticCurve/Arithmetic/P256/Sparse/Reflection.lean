/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program

/-! # The fixed sparse P-256 reflection in the complete common Window frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance

noncomputable section

lemma reflectionFits : Arithmetic.Sparse.width parameters ≤ 256 := by decide

/-- The canonical P-256 specialization keeps both complete original words. -/
def reflectionProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Arithmetic.Point.Window.encoding 256).width).toQuantum :=
  Arithmetic.Point.Window.Reflection.Sparse.fastProgram parameters reflectionFits

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance
