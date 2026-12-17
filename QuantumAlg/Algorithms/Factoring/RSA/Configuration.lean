/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Init

/-!
# Static member counts for chronological RSA batches

A configuration is a public construction parameter. It selects the real
terminal allocation, member loop and complete unordered-pair recovery scan.
It adds no runtime register or classical instruction.
-/

namespace QuantumAlg.Factoring.RSA

/-- The count is a construction index. Its instance carries only a lower-bound proof. -/
public class Configuration (additionalMembers : outParam Nat) : Prop where
  originalMembers : 14 ≤ additionalMembers

/-- The generic construction retains the original sixteen-member batch. -/
public instance defaultConfiguration : Configuration 14 := ⟨by decide⟩

/-- The count has already been checked against the original construction. -/
@[expose] public def Configuration.checked {extra : Nat} [configuration : Configuration extra] :
    { k : Nat // 14 ≤ k } :=
  ⟨extra, configuration.originalMembers⟩

/-- Actual member count beyond the first pair, with no hidden input data. -/
@[expose] public def Configuration.additionalMembers {extra : Nat} [Configuration extra] : Nat :=
  Configuration.checked.val

/-- Number of actual chronological members selected by the public configuration. -/
@[expose] public def membersPerBatch {extra : Nat} [Configuration extra] : Nat :=
  Configuration.additionalMembers + 2

/-- The RSA-2048 construction executes twenty members in every batch. -/
public lemma Configuration.rsa2048 : Configuration 18 := ⟨by decide⟩

/-- The RSA-2048 construction performs four complete batches. -/
@[expose] public def Configuration.rsa2048Batches : Nat := 4

end QuantumAlg.Factoring.RSA
