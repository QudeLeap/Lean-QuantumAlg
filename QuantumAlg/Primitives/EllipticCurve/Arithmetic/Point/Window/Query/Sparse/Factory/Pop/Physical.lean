/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Existing sparse bank and original table scope -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Sequence

structure BankScopeProgramData (params : Arithmetic.Sparse.Parameters)
    (capacity rowCount highRemaining lowWidth : Nat) (outer : RuntimeCtx .quantum) where
  within : Arithmetic.Sparse.width params ≤ capacity
  odd : Arithmetic.Sparse.modulus params % 2 = 1
  nontrivial : 1 < Arithmetic.Sparse.modulus params
  same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    outer.quantumLayout.wires
  bank : OwnedBank outer
  wholeBank : bank.layout.wires = outer.quantumLayout.wires
  frame : Outer.Frame outer capacity rowCount
  row : Fin rowCount
  stream : Fin 2
  bounded : highRemaining + lowWidth ≤ 15
  fits : 2 ^ lowWidth ≤ capacity

def bankScopeProgramData {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (bank : OwnedBank ctx) (wholeBank : bank.layout.wires = ctx.quantumLayout.wires)
    (frame : Outer.Frame ctx capacity rowCount) (row : Fin rowCount) (stream : Fin 2)
    (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity) :
    BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx where
  within := within
  odd := odd
  nontrivial := nontrivial
  same := same
  bank := bank
  wholeBank := wholeBank
  frame := frame
  row := row
  stream := stream
  bounded := bounded
  fits := fits

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
