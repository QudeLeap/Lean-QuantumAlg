/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Input

/-!
# Actual modulus and base inputs for runtime general order finding

The classical-only input frame holds two caller-owned words: the original
nominal canonical residue and the complete modulus with its boundary bit.
Only the declared width determines their shapes and physical keys. Source
modulus, base and order assumptions belong to interpretation and read laws.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

/-- The existing one-cell borrowed-base frame, before the actual modulus is added. -/
def baseContext (width : Nat) : RuntimeCtx .quantum := ShorSourceJoint.pre width

/-- A fixed fresh physical key follows the original borrowed base. -/
def modulusKey (width : Nat) : StorageKey := (baseContext width).canonicalFreshKey

/-- The actual modulus cell is structurally separate from the base cell. -/
lemma modulusFresh (width : Nat) : modulusKey width ∉ (baseContext width).keys :=
  (baseContext width).canonicalFreshKey_fresh

/-- Both actual caller-owned inputs remain live throughout sampling and recovery. -/
@[reducible] def pre (width : Nat) : RuntimeCtx .quantum :=
  (baseContext width).addBorrowedInput (modulusKey width) (.unsignedWord (width + 1))
    (modulusFresh width)

/-- The sampler begins with no local quantum system, while arbitrary references remain allowed. -/
lemma pre_quantumWires (width : Nat) : (pre width).quantumWires = [] := rfl

/-- Read the full actual modulus directly from its original borrowed cell. -/
def modulusSourceRef (width : Nat) : CInputRef (pre width) (.unsignedWord (width + 1)) :=
  .storage (CStorageRef.borrowedInputHead (baseContext width) (modulusKey width)
    (.unsignedWord (width + 1)) (modulusFresh width))

/-- Read the same original nominal base below the newly borrowed modulus cell. -/
def baseSourceRef (width : Nat) : CInputRef (pre width) (.canonicalResidue width) :=
  .storage { key := ShorSourceJoint.baseKey, role := .borrowedInput, slot := .there .here }

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
