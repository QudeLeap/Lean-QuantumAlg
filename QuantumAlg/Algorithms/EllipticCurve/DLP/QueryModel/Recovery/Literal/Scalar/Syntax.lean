/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public import QuantumAlg.Core.Base.Accounting.Space
import Mathlib.Data.Nat.Choose.Basic

/-! # Literal ECDLP space and time expressions for both declared endpoints -/

open Lean Elab Term Meta

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery

public meta section

/-- The larger of the two successive classical scratch allocations. -/
macro "declaredECCScratch% " field:term:max sample:term:max : term =>
  `(let f : Nat := $field
    let t : Nat := $sample
    let coefficient := fun width : Nat => (width + 1) * (2 * (width + 1) + 1) + 3
    max (25 * t + 9 * coefficient t + 16) (27 * f + 9 * coefficient f + 15))

/-- The complete live bank, public inputs, destinations and maximum scratch space. -/
macro "declaredECCResident% " field:term:max sample:term:max : term =>
  `(let f : Nat := $field
    let t : Nat := $sample
    SpacePool.ofCounts [(.quantumSystems 2, 2 * t + 1 + 2 * f),
      (.classicalBits, (declaredECCScratch% f t) + 6 * f + 4 * t + 8)])

/-- The owned and intermediate quantum and classical storage. -/
macro "declaredECCAuxiliary% " field:term:max sample:term:max : term =>
  `(let f : Nat := $field
    let t : Nat := $sample
    SpacePool.ofCounts [(.quantumSystems 2, 2 * t + 1 + 2 * f),
      (.classicalBits, (declaredECCScratch% f t) + 2 * f + 4 * t + 6)])

/-- The serial allowance pays for preparation, each attempt and final packing. -/
macro "declaredECCTime% " field:term:max sample:term:max repeats:term:max : term =>
  `(let f : Nat := $field
    let t : Nat := $sample
    let bank := 2 * t + 1 + 2 * f
    let gates := 2 * bank + 1 + 22 * t + 2 * (t + 3 * t.choose 2)
    let cnot := 6 * t + 2 * (2 * t.choose 2 + 3 * (t / 2))
    let readouts := 2 * bank + 2 * t
    let recovery := 42 * t + t * (248 * f + 644) + 119
    bank + $repeats * (gates + cnot + 1 + readouts + recovery) + 1)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery
