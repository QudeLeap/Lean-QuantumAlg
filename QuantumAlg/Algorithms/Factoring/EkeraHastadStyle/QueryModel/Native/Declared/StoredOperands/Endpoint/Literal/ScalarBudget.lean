/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space.Literal
import all QuantumAlg.Core.Base.Accounting.Space

/-! # The explicit scalar accounting fields of the actual EH entry -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

noncomputable section

/-- Explicit resident counts after adding its original borrowed input capacity. -/
def literalEhSpace (N count : Nat) (borrowed : Bool) : SpacePool .quantum :=
  let q := Nat.clog 2 N
  let m := q / 2 + 1
  let ell := (m + 1) / 2
  let first := ell + m
  let measured := first + ell
  let bank := measured + q
  let wide := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
  let bits := classicalSyntax q measured (allocationWidth q first ell wide) count
  let extra := if borrowed then Nat.clog 2 (N + 1) + 1 else 0
  SpacePool.ofCounts
    [(.quantumSystems 2, if count = 0 then 0 else bank), (.classicalBits, bits + extra)]

/-- Explicit static syntax budget for the same actual first and later batches. -/
def literalEhSize (N count : Nat) : Nat :=
  let q := Nat.clog 2 N
  let arithmetic := Nat.clog 2 (N + 1)
  let m := q / 2 + 1
  let ell := (m + 1) / 2
  let first := ell + m
  let measured := first + ell
  let bank := measured + q
  let wide := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
  completedSyntax count (96 * q + 390) measured
    (observationSyntax arithmetic first ell) (9 * bank + 5) (recoverySyntax q measured wide)

/-- Explicit original concurrent Fourier and reset clock allowance. -/
def literalEhTime (N count : Nat) : Nat :=
  let q := Nat.clog 2 N
  let m := q / 2 + 1
  let ell := (m + 1) / 2
  let first := ell + m
  let bank := first + ell + q
  16 * count * (2 + max
    (first + 5 * Nat.choose first 2 + (if first / 2 = 0 then 0 else 3))
    (ell + 5 * Nat.choose ell 2 + (if ell / 2 = 0 then 0 else 3))) +
    (17 * count - 1) * (if bank = 0 then 0 else 1)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
