/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Division.Source

/-!
# Original static parameters of the runtime query pair

The record groups only existing structural sizes, physical wire equality,
table references and feedback storage. It carries no modulus value, operands,
program, numerical witness or execution certificate. Its outcome and label
methods are the unchanged actual path type and existing two-query label.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

/-- Original query topology and actual storage, independent of values or semantic support. -/
structure DivisionParameters (w : Nat) (ctx : RuntimeCtx .quantum) where
  positive : 0 < w
  stream : Fin 2
  highRemaining : Nat
  lowWidth : Nat
  bounded : highRemaining + lowWidth ≤ 15
  fits : 2 ^ lowWidth ≤ w
  sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires
  frame : TableFrame ctx w (2 ^ (highRemaining + lowWidth + 1))
  feedback : Window.Sampling.Storage.Frame ctx w (w + 1) (2 ^ lowWidth)

namespace DivisionParameters

variable {w : Nat} {ctx : RuntimeCtx .quantum} (query : DivisionParameters w ctx)

/-- The original total whole-digit width. -/
def width : Nat := query.highRemaining + query.lowWidth

/-- The unchanged full actual outcome type of each of the two physical query calls. -/
abbrev Outcome (services : ClassicalOracleModel) : Type :=
  runtimeQueryOutcome w (ctx := ctx) (services := services) query.stream query.highRemaining
    query.lowWidth query.bounded query.fits query.sameWires
    (query.feedback.queryOutput (Nat.le_succ w)) query.feedback.queryMask
    query.feedback.parity query.feedback.temporary

/-- The same two-query output label; the second query reads the first actual returned Store. -/
def firstTwo {services : ClassicalOracleModel} (curve : CurveSpec w) (store : Store ctx)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)
    (path : query.Outcome services) : RuntimeBank.Prefix w :=
  seededFirstTwoOutput query.positive query.stream query.highRemaining query.lowWidth
    query.bounded query.fits query.frame curve store input numerator flags address
    query.sameWires query.feedback path

/-- The real preparation on a selected two-query record is its physical normal-bit flip. -/
lemma firstTwo_prepare_eq_flip {services : ClassicalOracleModel} (curve : CurveSpec w)
    (store : Store ctx) (input numerator : Fin (Nat.pow 2 (w + 1)))
    (flags : Frame.Controls) (address : Window.Address) (path : query.Outcome services)
    (selected : initialDigit query.stream query.width query.bounded
      (storedSeedInitial curve input numerator flags address) = true) :
    let after := query.firstTwo curve store input numerator flags address path
    prepareDivision query.stream query.width query.bounded after = normalFlip after := by
  intro after
  exact runtimeFirstTwo_prepare w (ctx := ctx) (services := services)
    query.positive query.stream query.highRemaining query.lowWidth query.bounded query.fits
    query.sameWires query.frame query.feedback store path curve.field.modulus
    (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags address
    (RuntimeWorkspace.withModulus w curve.field.extendedWord) selected

end DivisionParameters

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
