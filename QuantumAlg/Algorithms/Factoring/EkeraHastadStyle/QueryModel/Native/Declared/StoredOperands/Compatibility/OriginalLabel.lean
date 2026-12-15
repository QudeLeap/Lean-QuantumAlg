/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Label
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Placement
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-! # Original declared member under reduction and at degenerate public moduli -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native

noncomputable section

variable {N : Nat}

/-- Both generator and target depend only on the raw first coordinate. -/
lemma declaredMember_eq_of_first_toNat {ctx : RuntimeCtx .quantum}
    (wires : ctx.quantumWires = (layout N).wires)
    (left right : (ParameterShape N).Value)
    (same : left.first.toNat = right.first.toNat) :
    declaredMember N wires left = declaredMember N wires right := by
  have unitEq : parameterUnit left = parameterUnit right := by
    change OracleModel.WordQuery.rawUnit N left.first.toNat =
      OracleModel.WordQuery.rawUnit N right.first.toNat
    exact congrArg (OracleModel.WordQuery.rawUnit N) same
  have targetEq : parameterTarget left = parameterTarget right :=
    congrArg RSA.targetUnit unitEq
  unfold declaredMember
  rw [unitEq, targetEq]

/-- Reduction of the raw first coordinate preserves the full original member. -/
lemma declaredMember_eq_of_first_mod {ctx : RuntimeCtx .quantum} [NeZero N]
    (wires : ctx.quantumWires = (layout N).wires)
    (normalized original : (ParameterShape N).Value)
    (reduced : normalized.first.toNat = original.first.toNat % N) :
    declaredMember N wires normalized = declaredMember N wires original := by
  have unitEq : parameterUnit normalized = parameterUnit original := by
    change OracleModel.WordQuery.rawUnit N normalized.first.toNat =
      OracleModel.WordQuery.rawUnit N original.first.toNat
    have reducedTwice : normalized.first.toNat % N = original.first.toNat % N := by
      rw [reduced, Nat.mod_mod]
    exact (OracleModel.WordQuery.residueUnit_mod_eq N normalized.first.toNat).symm.trans
      ((congrArg (OracleModel.WordQuery.residueUnit N) reducedTwice).trans
        (OracleModel.WordQuery.residueUnit_mod_eq N original.first.toNat))
  have targetEq : parameterTarget normalized = parameterTarget original :=
    congrArg RSA.targetUnit unitEq
  unfold declaredMember
  rw [unitEq, targetEq]

/-- A fixed parameter is available without a sampled residue or a legality proof. -/
def zeroParameter (N : Nat) : (ParameterShape N).Value :=
  .product (.unsignedWord 0) (.product (.bit false) (.unsignedWord 0))

private lemma first_toNat_eq_zero_of_le_one (modulus : N ≤ 1)
    (parameter : (ParameterShape N).Value) : parameter.first.toNat = 0 := by
  have width : modulusBits N = 0 :=
    Nat.clog_of_right_le_one modulus 2
  have within := CShape.Value.toNat_lt parameter.first
  change parameter.first.toNat < 2 ^ modulusBits N at within
  have capacity : 2 ^ modulusBits N ≤ 1 := by rw [width, pow_zero]
  exact Nat.lt_one_iff.mp (within.trans_le capacity)

/-- At width zero the original selected member is a single fixed circuit. -/
lemma declaredMember_eq_zeroParameter {ctx : RuntimeCtx .quantum}
    (wires : ctx.quantumWires = (layout N).wires)
    (modulus : N ≤ 1) (parameter : (ParameterShape N).Value) :
    declaredMember N wires parameter = declaredMember N wires (zeroParameter N) :=
  declaredMember_eq_of_first_toNat wires parameter (zeroParameter N)
    ((first_toNat_eq_zero_of_le_one modulus parameter).trans
      (first_toNat_eq_zero_of_le_one modulus (zeroParameter N)).symm)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native
