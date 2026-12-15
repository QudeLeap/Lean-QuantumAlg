/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common

/-! # The actual bank allocation supplies its own paid-table naturality law

The existing sparse parameters and bank bounds internally supply the original
phantom record index. The same bankTableData, table allocation and runtimeCode
are consumed. No execution equation or source support is added to the caller
[dW19, qcnotes.tex:5381,5405].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- The original bank fields supply the record index for its exact actual table constructor. -/
private lemma actual_table_reference_natural
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer tableCtx : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) :
    ReferenceNatural
      ((bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
        data.frame data.row tableAllocation).runtimeCircuit
          (model := Call.Control.model services)) environment := by
  let spec : ModulusSpec capacity :=
    { modulus := Arithmetic.Sparse.modulus params
      two_le := Nat.succ_le_of_lt data.nontrivial
      le_capacity := by
        change Arithmetic.Sparse.modulus params ≤ 2 ^ capacity
        exact (Nat.le_of_lt (Arithmetic.Sparse.modulus_lt_capacity params)).trans
          (Nat.pow_le_pow_right Nat.zero_lt_two data.within) }
  exact TableFrame.runtimeCircuit_reference_natural
    (gates := AlgorithmGate.model) (oracles := .empty) (services := services)
    (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
      data.frame data.row tableAllocation) spec environment

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
