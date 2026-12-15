/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Oracle.ZeroReflection.Phase.Resources
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Resources

/-! # Literal native counts in the actual controlled source reflection -/

namespace QuantumAlg.ZeroReflection

noncomputable section

open EncodedBit.Word.OneDirtyLayout

private def controlledLiteralSingles (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 2 else if n = 2 then 7 else 2 * n + 3

private def controlledLiteralCNOTs (n : Nat) : Nat :=
  if n = 1 then 1 else 0

private def controlledLiteralToffolis (n : Nat) : Nat :=
  if n = 2 then 1 else if n = 3 then 4 else if n = 4 then 10
  else if 5 ≤ n then 8 * (n - 3) else 0

/-- The original controlled reflection pays exactly these three native event multiplicities. -/
lemma controlledElementaryEventPool_eq_literals (oracles : OracleModel) (n : Nat)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    let model := ExecutionModel.quantum AlgorithmGate.model oracles operations services
    controlledElementaryEventPool oracles n operations services =
      controlledLiteralSingles n • ResourcePool.singleton (model := model) (.gate .singleQubit) +
      controlledLiteralCNOTs n • ResourcePool.singleton (model := model) (.gate .cnot) +
      controlledLiteralToffolis n • ResourcePool.singleton (model := model) (.gate .toffoli) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 =>
      simp [controlledElementaryEventPool, controlledLiteralSingles, controlledLiteralCNOTs,
        controlledLiteralToffolis, gateCount]
  | extra + 5 =>
      have lower : 5 ≤ extra + 5 := by omega
      rw [show controlledElementaryEventPool oracles (extra + 5) operations services =
        (2 * (extra + 5) + 3) • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services) (.gate .singleQubit) +
        gateCount (extra + 5) • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services) (.gate .toffoli)
        from rfl, gateCount_of_five_le lower]
      simp [controlledLiteralSingles, controlledLiteralCNOTs, controlledLiteralToffolis, lower]

/-- The sequential duration of the same elementary reflection is the sum of these counts. -/
lemma controlledElementaryGateCount_eq_literals (n : Nat) :
    controlledElementaryGateCount n =
      controlledLiteralSingles n + controlledLiteralCNOTs n + controlledLiteralToffolis n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | extra + 5 =>
      have lower : 5 ≤ extra + 5 := by omega
      rw [controlledElementaryGateCount_of_five_le lower]
      simp [controlledLiteralSingles, controlledLiteralCNOTs, controlledLiteralToffolis, lower]
      omega

end

end QuantumAlg.ZeroReflection
