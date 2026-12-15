/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Oracle.ZeroReflection.Resources
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-! # Literal native multiplicities for the shared zero-reflection routes -/

namespace QuantumAlg.ZeroReflection

noncomputable section

open EncodedBit.Word.OneDirtyLayout

private def literalSingleQubit (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 4 else if n = 3 then 9 else 2 * n + 3

private def literalCNOT (n : Nat) : Nat :=
  if n = 2 then 1 else 0

private def literalToffoli (n : Nat) : Nat :=
  if n = 3 then 1 else if n = 4 then 4 else if n = 5 then 10
    else if 6 ≤ n then 8 * (n - 4) else 0

private lemma literalSingleQubit_eq (n : Nat) :
    literalSingleQubit n = elementarySingleQubitCount n := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | extra + 4 =>
      simp [literalSingleQubit, elementarySingleQubitCount]

private lemma literalCNOT_eq (n : Nat) : literalCNOT n = elementaryCNOTCount n :=
  (zeroReflection_elementaryCNOTCount_table n).symm

private lemma literalToffoli_eq (n : Nat) : literalToffoli n = elementaryToffoliCount n := by
  rw [zeroReflection_elementaryToffoliCount_table]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | extra + 6 =>
      have lower : 6 ≤ extra + 6 := by omega
      have eq : extra + 6 - 4 = extra + 2 := by omega
      simp [literalToffoli, lower, eq]

/-- The old exact resource pool expressed as three explicit native occurrences. -/
lemma elementaryEventPool_eq_literals (oracles : OracleModel) (n : Nat)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    let model := ExecutionModel.quantum AlgorithmGate.model oracles operations services
    elementaryEventPool oracles n operations services =
      literalSingleQubit n • ResourcePool.singleton (model := model) (.gate .singleQubit) +
      literalCNOT n • ResourcePool.singleton (model := model) (.gate .cnot) +
      literalToffoli n • ResourcePool.singleton (model := model) (.gate .toffoli) := by
  simp only [literalSingleQubit_eq, literalCNOT_eq, literalToffoli_eq]
  match n with
  | 0 | 1 | 2 | 3 | extra + 4 =>
      simp [elementaryEventPool, elementarySingleQubitCount, elementaryCNOTCount,
        elementaryToffoliCount]

/-- Every unit-only duration is the sum of the three explicit multiplicities. -/
lemma elementaryGateCount_eq_literals (n : Nat) :
    elementaryGateCount n = literalSingleQubit n + literalCNOT n + literalToffoli n := by
  rw [literalSingleQubit_eq, literalCNOT_eq, literalToffoli_eq]
  match n with
  | 0 | 1 | 2 | 3 => decide
  | extra + 4 =>
      simp [elementaryGateCount, elementarySingleQubitCount, elementaryCNOTCount,
        elementaryToffoliCount]
      omega

end

end QuantumAlg.ZeroReflection
