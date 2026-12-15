/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.Circuit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Size

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.NonQuery

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Query
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Reflection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources

/-! # Count all six scoped queries and every unchanged native arithmetic child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
open Arithmetic.Point Arithmetic.Point.Window Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

variable {ctx : RuntimeCtx .quantum} {high low : Nat} {bounded : high + low ≤ 15}
  (data : WindowProgramData SparseInstance.parameters 256 high low ctx bounded)
  (wires : (QubitLayout.canonical (Arithmetic.Point.Window.encoding 256).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ position, (data.feedback.parity position).role = .workspace)
  (services : ClassicalOracleModel)

private lemma p256_scoped_chain_static_size :
    (data.physicalScopedChain wires roles services SparseInstance.reflectionProgram).size ≤
      19 + six_scoped_query_sizes (data.physicalScopedQuery wires roles services) +
        591146238 := by
  let query := data.physicalScopedQuery wires roles services
  let child := data.scopedChainChildrenWith query
    (data.physical.native SparseInstance.reflectionProgram)
  exact (chain_static_size child).trans_le
    (Nat.add_le_add_left (p256_scoped_non_query_static_le data services query) _)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
