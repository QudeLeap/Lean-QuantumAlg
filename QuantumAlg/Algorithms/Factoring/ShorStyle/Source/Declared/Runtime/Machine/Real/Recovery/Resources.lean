/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources

/-! # Paid arithmetic prefixes of the capacity-Shor factor recovery -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def charge (label : Resource.ClassicalOpLabel) : ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    label))

/-- The same order-recovery prefix charges the two nominal conversions around the paid scan. -/
lemma orderPrefix_pool_le (refs : Refs ctx width)
    (path : (orderPrefix (model := model) refs).Path) :
    (orderPrefix (model := model) refs).resourcePool path ≤
      charge (.residueEncoding .pack width) +
        (OrderRecovery.Native.Runtime.eventEnvelope model width (2 * width) +
          charge (.nominalEncoding (.unpackOption (orderWidth width)))) := by
  let recovered := OrderRecovery.Native.Runtime.into (model := model) refs.modulus
    (read refs.base) refs.phase refs.order
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (packBase refs)).eventTrace path.1 ++
      (recovered.eventTrace path.2.1 ++
        (BitWord.instruction (execution := model) (unpackOrder refs)).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace]
  exact add_le_add le_rfl (add_le_add
    (OrderRecovery.Native.Runtime.nativeRecovery_into_pool_le refs.modulus (read refs.base)
      refs.phase refs.order path.2.1) le_rfl)

/-- The real half-order shift precedes native modular power on the original stored modulus. -/
lemma powerPrefix_pool_le (refs : Refs ctx width)
    (path : (powerPrefix (model := model) refs).Path) :
    (powerPrefix (model := model) refs).resourcePool path ≤
      charge (.wordUnary .shiftRight (orderWidth width)) +
        Modular.NativePower.Runtime.eventEnvelope model width (orderWidth width) := by
  let powered := Modular.NativePower.Runtime.into (model := model) refs.modulus
    (read refs.base) (read refs.halfOrder) refs.halfPower
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (halveOrder refs)).eventTrace path.1 ++
      powered.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace]
  exact add_le_add le_rfl (Modular.NativePower.Runtime.into_pool_le refs.modulus
    (read refs.base) (read refs.halfOrder) refs.halfPower path.2)

/-- Each actual adjacent reduction pays its real clearing operation and full lexical GCD. -/
lemma adjacentGCD_pool_le (refs : Refs ctx width) (successor : Bool)
    (path : (adjacentGCD (model := model) refs successor).Path) :
    (adjacentGCD (model := model) refs successor).resourcePool path ≤
      FactorRecovery.NativeAdjacentWord.eventEnvelope model successor width +
        (charge (.wordBinary .bitXor (width + 1)) +
          NumberTheory.GCD.nativeEnvelope model (width + 1)) := by
  let adjacent := FactorRecovery.NativeAdjacentWord.code (model := model) successor
    (read refs.halfPower) refs.adjacent
  let gcd := NumberTheory.GCD.lexicalBody (model := model)
    (.product (read refs.adjacent) refs.modulus) refs.candidate
  change ResourcePool.ofList (adjacent.eventTrace path.1 ++
    ((BitWord.instruction (execution := model) (clearWord refs.candidate)).eventTrace path.2.1 ++
      gcd.eventTrace path.2.2)) ≤ _
  have clearTrace := BitWord.bitWord_instruction_eventTrace (execution := model)
    (clearWord refs.candidate) path.2.1
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append, clearTrace]
  exact add_le_add (FactorRecovery.NativeAdjacentWord.code_pool_le successor
    (read refs.halfPower) refs.adjacent path.1) (add_le_add le_rfl
      (NumberTheory.GCD.gcdLexical_pool_le (.product (read refs.adjacent) refs.modulus)
        refs.candidate path.2.2))

omit [BitWord.Selected model] in
private lemma seq_pool (left right : Circuit model ctx ctx) (path : (left.seq right).Path) :
    (left.seq right).resourcePool path = left.resourcePool path.1 + right.resourcePool path.2 :=
  ResourcePool.ofList_append _ _

private lemma instruction_pool {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    (BitWord.instruction (execution := model) op).resourcePool path = charge op.label := by
  unfold Circuit.resourcePool
  rw [BitWord.bitWord_instruction_eventTrace]
  rfl

private def packBudget (width : Nat) : ResourcePool model :=
  charge (.nominalEncoding (.packOption width))

private def packVerifiedBudget (width : Nat) : ResourcePool model :=
  charge (.wordResize (width + 1) width) + packBudget (model := model) width

private def verificationBudget (width : Nat) : ResourcePool model :=
  PaidVerification.eventBudget (model := model) (width + 1) +
    packVerifiedBudget (model := model) width

private def adjacentBudget (successor : Bool) (width : Nat) : ResourcePool model :=
  FactorRecovery.NativeAdjacentWord.eventEnvelope model successor width +
    (charge (.wordBinary .bitXor (width + 1)) +
      NumberTheory.GCD.nativeEnvelope model (width + 1))

private def selectionBudget (width : Nat) : ResourcePool model :=
  adjacentBudget (model := model) false width +
    (PaidVerification.eventBudget (model := model) (width + 1) +
      ResourcePool.max (packVerifiedBudget (model := model) width)
        (adjacentBudget (model := model) true width + verificationBudget (model := model) width))

private def prefixBudget (width : Nat) : ResourcePool model :=
  charge (.residueEncoding .pack width) +
    (OrderRecovery.Native.Runtime.eventEnvelope model width (2 * width) +
      charge (.nominalEncoding (.unpackOption (orderWidth width))))

private def halfBudget (width : Nat) : ResourcePool model :=
  (charge (.wordUnary .shiftRight (orderWidth width)) +
    Modular.NativePower.Runtime.eventEnvelope model width (orderWidth width)) +
      selectionBudget (model := model) width

private def guardBudget (width : Nat) : ResourcePool model :=
  charge (.wordBinary .bitXor (orderWidth width)) +
    (charge (.bit .not) + (charge (.wordBinary .lessThan (orderWidth width)) +
      (charge (.bit .and) + charge (.bit .and))))

private def rejectBudget (width : Nat) : ResourcePool model :=
  charge (.bit .xor) + packBudget (model := model) width

private def earlyBudget (width : Nat) : ResourcePool model :=
  charge (.wordResize width (width + 1)) + verificationBudget (model := model) width

private def evenBudget (width : Nat) : ResourcePool model :=
  ConstantWord.envelope model (width + 1) + verificationBudget (model := model) width

private def oddBudget (width : Nat) : ResourcePool model :=
  ResourcePool.max (earlyBudget (model := model) width)
    (prefixBudget (model := model) width + (guardBudget (model := model) width +
      ResourcePool.max (halfBudget (model := model) width) (rejectBudget (model := model) width)))

/-- The complete native pool covers both original dispatch levels and each paid arithmetic arm. -/
def eventBudget (width : Nat) : ResourcePool model :=
  charge (.wordBinary .bitXor (width + 1)) +
    (ConstantWord.envelope model (width + 1) +
      ResourcePool.max (oddBudget (model := model) width) (evenBudget (model := model) width))

omit [BitWord.Selected model] in
private lemma seq_le {left right : Circuit model ctx ctx} {first second : ResourcePool model}
    (head : ∀ path, left.resourcePool path ≤ first)
    (tail : ∀ path, right.resourcePool path ≤ second) (path : (left.seq right).Path) :
    (left.seq right).resourcePool path ≤ first + second :=
  (seq_pool left right path).trans_le (add_le_add (head path.1) (tail path.2))

omit [BitWord.Selected model] in
private lemma bit_le {control : CInputRef ctx .bit} {left right : Circuit model ctx ctx}
    {first second : ResourcePool model}
    (yes : ∀ path, left.resourcePool path ≤ first)
    (no : ∀ path, right.resourcePool path ≤ second)
    (path : (Circuit.ifBit control left right).Path) :
    (Circuit.ifBit control left right).resourcePool path ≤ ResourcePool.max first second := by
  change left.Path ⊕ right.Path at path
  cases path with
  | inl selected => exact (yes selected).trans (ResourcePool.le_max_left _ _)
  | inr selected => exact (no selected).trans (ResourcePool.le_max_right _ _)

private lemma instruction_le {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    (BitWord.instruction (execution := model) op).resourcePool path ≤ charge op.label :=
  (instruction_pool op path).le

private lemma pack_le (refs : Refs ctx width) (path : (pack (model := model) refs).Path) :
    (pack (model := model) refs).resourcePool path ≤ packBudget (model := model) width :=
  instruction_le (packResult refs) path

private lemma verified_pack_pool_le (refs : Refs ctx width)
    (path : (packVerified (model := model) refs).Path) :
    (packVerified (model := model) refs).resourcePool path ≤
      packVerifiedBudget (model := model) width :=
  seq_le (instruction_le (resizeResult refs)) (pack_le refs) path

private lemma verify_pack_pool_le (refs : Refs ctx width)
    (path : (verifyAndPack (model := model) refs).Path) :
    (verifyAndPack (model := model) refs).resourcePool path ≤
      verificationBudget (model := model) width :=
  seq_le (PaidVerification.code_pool_le (verification refs)) (verified_pack_pool_le refs) path

private lemma selected_pool_le (refs : Refs ctx width)
    (path : (selectFactor (model := model) refs).Path) :
    (selectFactor (model := model) refs).resourcePool path ≤
      selectionBudget (model := model) width :=
  seq_le (adjacentGCD_pool_le refs false) (seq_le
    (PaidVerification.code_pool_le (verification refs)) (bit_le (verified_pack_pool_le refs)
      (seq_le (adjacentGCD_pool_le refs true) (verify_pack_pool_le refs)))) path

private lemma half_pool_le (refs : Refs ctx width) (path : (halfOrder (model := model) refs).Path) :
    (halfOrder (model := model) refs).resourcePool path ≤ halfBudget (model := model) width :=
  seq_le (powerPrefix_pool_le refs) (selected_pool_le refs) path

private lemma check_pool_le (refs : Refs ctx width) (path : (checkOrder (model := model)
    refs).Path) : (checkOrder (model := model) refs).resourcePool path ≤
      guardBudget (model := model) width :=
  seq_le (instruction_le (clearWord refs.zeroOrder)) (seq_le (instruction_le (orderEven refs))
    (seq_le (instruction_le (orderPositive refs)) (seq_le (instruction_le (orderPositiveEven refs))
      (instruction_le (orderPresent refs))))) path

private lemma reject_pool_le (refs : Refs ctx width) (path : (reject (model := model) refs).Path) :
    (reject (model := model) refs).resourcePool path ≤ rejectBudget (model := model) width :=
  seq_le (instruction_le (clearAcceptedOp refs)) (pack_le refs) path

private lemma guard_pool_le (refs : Refs ctx width)
    (path : (guardOrder (model := model) refs).Path) :
    (guardOrder (model := model) refs).resourcePool path ≤
      guardBudget (model := model) width +
        ResourcePool.max (halfBudget (model := model) width) (rejectBudget (model := model) width)
          :=
  seq_le (check_pool_le refs) (bit_le (half_pool_le refs) (reject_pool_le refs)) path

private lemma early_pool_le (refs : Refs ctx width) (path : (early (model := model) refs).Path) :
    (early (model := model) refs).resourcePool path ≤ earlyBudget (model := model) width :=
  seq_le (instruction_le (loadEarly refs)) (verify_pack_pool_le refs) path

private lemma even_pool_le (refs : Refs ctx width) (path : (even (model := model) refs).Path) :
    (even (model := model) refs).resourcePool path ≤ evenBudget (model := model) width :=
  seq_le (ConstantWord.constantWord_pool_le refs.candidate 2) (verify_pack_pool_le refs) path

private lemma odd_pool_le (refs : Refs ctx width) (path : (oddBranch (model := model) refs).Path) :
    (oddBranch (model := model) refs).resourcePool path ≤ oddBudget (model := model) width :=
  bit_le (early_pool_le refs) (seq_le (orderPrefix_pool_le refs) (guard_pool_le refs)) path

private lemma dispatch_pool_le (refs : Refs ctx width)
    (path : (dispatch (model := model) refs).Path) :
    (dispatch (model := model) refs).resourcePool path ≤
      ResourcePool.max (oddBudget (model := model) width) (evenBudget (model := model) width) :=
  bit_le (odd_pool_le refs) (even_pool_le refs) path

/-- Every actual recovery path fits the capacity-only allowance, including the modular check. -/
lemma code_pool_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).resourcePool path ≤ eventBudget (model := model) width :=
  seq_le (instruction_le (clearWord refs.zero)) (seq_le (ConstantWord.constantWord_pool_le
    refs.one 1) (dispatch_pool_le refs)) path

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
