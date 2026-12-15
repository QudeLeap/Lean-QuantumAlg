/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope

/-!
# Real scratch separation under the two allocated common constant words

The original writable scratch is a live old entry. Both new word keys avoid
it by actual context freshness. Original structural p reads retain precisely
their old storage support. A genuinely fresh outer scratch entry therefore
discharges the source separation internally, including structural p operands.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

variable {w : Nat} {outer : RuntimeCtx .quantum}

/-- Every supplied writable scratch denotes one actual old context key. -/
private lemma scratch_key_member (scratch : CWriteRef outer .bit) :
    scratch.key ∈ outer.keys :=
  CInputRef.storageKeys_subset_context (readBit scratch)
    (by change scratch.key ∈ [scratch.key]; exact List.mem_singleton_self scratch.key)

/-- The actual first allocation cannot alias the supplied old scratch. -/
lemma scoped_scratch_ne_plus (input : CInputRef outer (.unsignedWord (w + 1)))
    (scratch : CWriteRef outer .bit) :
    (scratchInConstants (w := w) scratch).key ≠ (Constants.Scope.refs input).plus.key := by
  change scratch.key ≠ Constants.Scope.plusKey outer
  intro same
  have member : scratch.key ∈ outer.keys := scratch_key_member scratch
  rw [same] at member
  change outer.canonicalFreshKey ∈ outer.keys at member
  exact outer.canonicalFreshKey_fresh member

/-- The next actual allocation also avoids the old scratch, beneath the genuine first word. -/
lemma scoped_scratch_ne_half (input : CInputRef outer (.unsignedWord (w + 1)))
    (scratch : CWriteRef outer .bit) :
    (scratchInConstants (w := w) scratch).key ≠ (Constants.Scope.refs input).half.key := by
  change scratch.key ≠ Constants.Scope.halfKey outer (w + 1)
  intro same
  have fresh := (Constants.Scope.plusCtx outer (w + 1)).canonicalFreshKey_fresh
  change Constants.Scope.halfKey outer (w + 1) ∉
    Constants.Scope.plusKey outer :: outer.keys at fresh
  exact fresh (List.mem_cons_of_mem _ (same ▸ scratch_key_member scratch))

/-- The two real lexical lifts preserve the exact original source-key separation. -/
lemma scoped_scratch_input (input : CInputRef outer (.unsignedWord (w + 1)))
    (scratch : CWriteRef outer .bit) (separate : scratch.key ∉ input.storageKeys) :
    (scratchInConstants (w := w) scratch).key ∉
      (Constants.Scope.refs input).input.storageKeys := by
  change scratch.key ∉ (Constants.Scope.refs input).input.storageKeys
  have keys : (Constants.Scope.refs input).input.storageKeys = input.storageKeys := by
    unfold Constants.Scope.refs
    rw [CInputRef.storageKeys_underWorkspace, CInputRef.storageKeys_underWorkspace]
  rw [keys]
  exact separate

/-- A real newly owned outer bit is separated from every old structural p operand. -/
lemma scoped_fresh_scratch_input (input : CInputRef outer (.unsignedWord (w + 1))) :
    let scratch := CWriteRef.workspaceHead outer outer.canonicalFreshKey .bit
      outer.canonicalFreshKey_fresh
    let lifted := input.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh
    (scratchInConstants (w := w) scratch).key ∉
      (Constants.Scope.refs lifted).input.storageKeys := by
  let scratch := CWriteRef.workspaceHead outer outer.canonicalFreshKey .bit
    outer.canonicalFreshKey_fresh
  let lifted := input.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh
  have separate : scratch.key ∉ lifted.storageKeys := by
    change outer.canonicalFreshKey ∉
      (input.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh).storageKeys
    rw [CInputRef.storageKeys_underWorkspace]
    exact fun present => outer.canonicalFreshKey_fresh
      (CInputRef.storageKeys_subset_context input present)
  exact scoped_scratch_input lifted scratch separate

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
