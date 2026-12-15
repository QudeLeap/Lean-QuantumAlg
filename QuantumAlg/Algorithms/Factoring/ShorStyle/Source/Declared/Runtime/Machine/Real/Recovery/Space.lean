/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Space
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Space
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Live storage of actual paid factor recovery at the source capacity -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

/-- The largest native subroutine allowance is the stored-input order recovery scratch. -/
def scratch (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.ofShape (.bits (28 * width + 15))

private def Fits (code : Circuit model ctx ctx) (extra : SpacePool model.kind) : Prop :=
  ∀ path : code.Path,
    code.peakResidentSpace path ≤ ctx.residentSpace + extra ∧
    code.peakAuxiliarySpace path ≤ ctx.auxiliarySpace + extra

omit [BitWord.Selected model] in
private lemma Fits.seq {left right : Circuit model ctx ctx} {extra : SpacePool model.kind}
    (first : Fits left extra) (second : Fits right extra) : Fits (left.seq right) extra := by
  intro path
  rw [Circuit.peakResidentSpace_seq, Circuit.peakAuxiliarySpace_seq]
  exact ⟨SpacePool.max_le (first path.1).1 (second path.2).1,
    SpacePool.max_le (first path.1).2 (second path.2).2⟩

omit [BitWord.Selected model] in
private lemma Fits.ifBit {flag : CInputRef ctx .bit} {left right : Circuit model ctx ctx}
    {extra : SpacePool model.kind} (yes : Fits left extra) (no : Fits right extra) :
    Fits (.ifBit flag left right) extra := by
  intro path
  change left.Path ⊕ right.Path at path
  cases path with
  | inl selected => exact yes selected
  | inr selected => exact no selected

omit [BitWord.Selected model] in
private lemma Fits.widen {code : Circuit model ctx ctx} {extra allowance : SpacePool model.kind}
    (bounded : Fits code extra) (more : extra ≤ allowance) : Fits code allowance :=
  fun path => ⟨(bounded path).1.trans (add_le_add le_rfl more),
    (bounded path).2.trans (add_le_add le_rfl more)⟩

omit [BitWord.Selected model] in
private lemma zero_le_space (extra : SpacePool model.kind) : 0 ≤ extra :=
  fun axis => Nat.zero_le (extra axis)

private lemma instruction_fits {input output : CShape}
    (op : ClassicalOp input output ctx ctx) (extra : SpacePool model.kind) :
    Fits (BitWord.instruction (execution := model) op) extra := by
  intro path
  unfold BitWord.instruction
  rw [Circuit.peakResidentSpace_classical, Circuit.peakAuxiliarySpace_classical]
  exact ⟨le_add_of_nonneg_right (zero_le_space extra), le_add_of_nonneg_right (zero_le_space extra)⟩

private lemma constant_fits (output : CWriteRef ctx (.unsignedWord width)) (value : Nat)
    (extra : SpacePool model.kind) : Fits (ConstantWord.circuit (model := model) output value)
      extra :=
  fun path => ⟨(ConstantWord.constantWord_resident_le output value path).trans
      (le_add_of_nonneg_right (zero_le_space extra)),
    (ConstantWord.constantWord_auxiliary_le output value path).trans
      (le_add_of_nonneg_right (zero_le_space extra))⟩

omit [BitWord.Selected model] in
private lemma bits_le_scratch {bits : Nat} (bounded : bits ≤ 28 * width + 15) :
    SpacePool.ofShape (kind := model.kind) (.bits bits) ≤ scratch model.kind width := by
  intro axis
  cases model <;> cases axis <;> simp [scratch, SpacePool.ofShape, CShape.bitWidth, bounded]

private lemma recoveredFits (refs : Refs ctx width) :
    Fits (OrderRecovery.Native.Runtime.into (model := model) refs.modulus (read refs.base)
      refs.phase refs.order) (scratch model.kind width) := by
  have arithmetic : OrderRecovery.Native.Runtime.actualExtraClassicalBits width (2 * width) ≤
      28 * width + 15 := by
    unfold OrderRecovery.Native.Runtime.actualExtraClassicalBits
    omega
  apply Fits.widen _ (bits_le_scratch arithmetic)
  intro path
  exact ⟨OrderRecovery.Native.Runtime.nativeRecovery_into_resident_le refs.modulus
    (read refs.base) refs.phase refs.order path,
    OrderRecovery.Native.Runtime.nativeRecovery_into_auxiliary_le refs.modulus
      (read refs.base) refs.phase refs.order path⟩

private lemma powerFits (refs : Refs ctx width) :
    Fits (Modular.NativePower.Runtime.into (model := model) refs.modulus (read refs.base)
      (read refs.halfOrder) refs.halfPower) (scratch model.kind width) := by
  apply Fits.widen _ (bits_le_scratch (show 8 * width + 2 ≤ 28 * width + 15 by omega))
  intro path
  exact ⟨Modular.NativePower.Runtime.into_resident_le refs.modulus (read refs.base)
    (read refs.halfOrder) refs.halfPower path,
    Modular.NativePower.Runtime.into_auxiliary_le refs.modulus (read refs.base)
      (read refs.halfOrder) refs.halfPower path⟩

private lemma gcdFits (refs : Refs ctx width) :
    Fits (NumberTheory.GCD.lexicalBody (model := model)
      (.product (read refs.adjacent) refs.modulus) refs.candidate) (scratch model.kind width) := by
  apply Fits.widen _ (bits_le_scratch (show 4 * (width + 1) + 1 ≤ 28 * width + 15 by omega))
  intro path
  exact ⟨NumberTheory.GCD.gcdLexical_resident_le (.product (read refs.adjacent) refs.modulus)
    refs.candidate path, NumberTheory.GCD.gcdLexical_auxiliary_le
      (.product (read refs.adjacent) refs.modulus) refs.candidate path⟩

private lemma adjacentFits (refs : Refs ctx width) (successor : Bool) :
    Fits (adjacentGCD (model := model) refs successor) (scratch model.kind width) := by
  unfold adjacentGCD clear
  apply Fits.seq
  · intro path
    exact ⟨(FactorRecovery.NativeAdjacentWord.code_resident_le successor (read refs.halfPower)
      refs.adjacent path).trans (le_add_of_nonneg_right (zero_le_space _)),
      (FactorRecovery.NativeAdjacentWord.code_auxiliary_le successor (read refs.halfPower)
        refs.adjacent path).trans (le_add_of_nonneg_right (zero_le_space _))⟩
  · exact Fits.seq (instruction_fits _ _) (gcdFits refs)

private lemma verifierFits (refs : Refs ctx width) :
    Fits (PaidVerification.code (model := model) (verification refs)) (scratch model.kind width) :=
  fun path => ⟨(PaidVerification.code_resident_le (verification refs) path).trans
      (le_add_of_nonneg_right (zero_le_space _)),
    (PaidVerification.code_auxiliary_le (verification refs) path).trans
      (le_add_of_nonneg_right (zero_le_space _))⟩

private lemma packedFits (refs : Refs ctx width) :
    Fits (packVerified (model := model) refs) (scratch model.kind width) :=
  Fits.seq (instruction_fits _ _) (instruction_fits _ _)

private lemma verifyPackFits (refs : Refs ctx width) :
    Fits (verifyAndPack (model := model) refs) (scratch model.kind width) :=
  Fits.seq (verifierFits refs) (packedFits refs)

private lemma selectFits (refs : Refs ctx width) :
    Fits (selectFactor (model := model) refs) (scratch model.kind width) :=
  Fits.seq (adjacentFits refs false) (Fits.seq (verifierFits refs)
    (Fits.ifBit (packedFits refs) (Fits.seq (adjacentFits refs true) (verifyPackFits refs))))

private lemma halfFits (refs : Refs ctx width) :
    Fits (halfOrder (model := model) refs) (scratch model.kind width) :=
  Fits.seq (Fits.seq (instruction_fits _ _) (powerFits refs)) (selectFits refs)

private lemma prefixFits (refs : Refs ctx width) :
    Fits (orderPrefix (model := model) refs) (scratch model.kind width) :=
  Fits.seq (instruction_fits _ _) (Fits.seq (recoveredFits refs) (instruction_fits _ _))

private lemma flagFits (refs : Refs ctx width) :
    Fits (checkOrder (model := model) refs) (scratch model.kind width) :=
  Fits.seq (instruction_fits _ _) (Fits.seq (instruction_fits _ _) (Fits.seq
    (instruction_fits _ _) (Fits.seq (instruction_fits _ _) (instruction_fits _ _))))

private lemma guardedFits (refs : Refs ctx width) :
    Fits (guardOrder (model := model) refs) (scratch model.kind width) :=
  Fits.seq (flagFits refs) (Fits.ifBit (halfFits refs)
    (Fits.seq (instruction_fits _ _) (instruction_fits _ _)))

private lemma codeFits (refs : Refs ctx width) :
    Fits (code (model := model) refs) (scratch model.kind width) :=
  Fits.seq (instruction_fits _ _) (Fits.seq (constant_fits refs.one 1 _)
    (Fits.ifBit (Fits.ifBit (Fits.seq (instruction_fits _ _) (verifyPackFits refs))
      (Fits.seq (prefixFits refs) (guardedFits refs)))
      (Fits.seq (constant_fits refs.candidate 2 _) (verifyPackFits refs))))

/-- The paid branch actually taken fits the caller's resident storage plus native scratch. -/
lemma code_resident_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).peakResidentSpace path ≤
      ctx.residentSpace + scratch model.kind width :=
  (codeFits refs path).1

/-- The same supported path bounds actual auxiliary roles, including the live division pair. -/
lemma code_auxiliary_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + scratch model.kind width :=
  (codeFits refs path).2

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
