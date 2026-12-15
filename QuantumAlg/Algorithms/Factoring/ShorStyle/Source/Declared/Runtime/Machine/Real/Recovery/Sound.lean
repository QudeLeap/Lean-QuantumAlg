/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Good.Route

/-!
# Soundness of every present factor after actual recovery

All arms that can return a value pass the paid range and divisibility
checks on the same stored modulus. The rejecting arm packs an empty option.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width N : Nat}

private lemma rejected (refs : Refs ctx width) (store : Store ctx) :
    (rejectStep (model := model) refs store).1.read (read refs.output) = .optionNone := by
  let cleared := store.applyOp (clearAcceptedOp refs)
  have tag : cleared.read (read refs.accepted) = .bit false := by
    refine (Store.read_applyOp_output store (clearAcceptedOp refs)).trans ?_
    change Resource.BitOpcode.eval .xor
      (.product (store.read (read refs.accepted)) (store.read (read refs.accepted))) = .bit false
    cases value : store.read (read refs.accepted) with
    | bit accepted => exact congrArg CShape.Value.bit (Bool.xor_self accepted)
  refine (Store.read_applyOp_output cleared (packResult refs)).trans ?_
  change CShape.packOption (.product (cleared.read (read refs.accepted))
    (cleared.read (read refs.resultWord))) = _
  rw [tag]
  rfl

/-- Every present output of the actual paid branch tree names a declared prime factor. -/
lemma step_sound (refs : Refs ctx width) (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (fits : N ≤ 2 ^ width) (store : Store ctx) (represented : (store.read refs.modulus).toNat = N)
    (route : OddRouteFrame refs) (power : PowerFrame refs)
    (selection : SelectionFrame refs) (verified : PaidVerification.Separation (verification refs))
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys)
    (factor : Fin (2 ^ width))
    (present : (step (model := model) refs store).1.read (read refs.output) =
      .optionSome (.unsignedWord factor)) :
    factor.val = declared.leftFactor ∨ factor.val = declared.rightFactor := by
  let initial := initializedStore (model := model) refs store
  have constants := initialized_constants (model := model) refs store route.oneZero
  have initialModulus : (initial.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (initialized_read_other (model := model) refs store refs.modulus
      (route.initializeModulus _ (by simp [initialKeys]))
      (route.initializeModulus _ (by simp [initialKeys])))).trans represented
  have afterCandidate (loaded : Store ctx)
      (readOther : ∀ {shape : CShape} (other : CInputRef ctx shape),
        refs.candidate.key ∉ other.storageKeys → loaded.read other = initial.read other)
      (result : (verifyStep (model := model) refs loaded).1.read (read refs.output) =
        .optionSome (.unsignedWord factor)) :
      factor.val = declared.leftFactor ∨ factor.val = declared.rightFactor :=
    verify_sound (model := model) refs loaded verified divisionCandidate resultAccepted
      ((congrArg CShape.Value.toNat (readOther _ selection.candidateOne)).trans constants.1)
      ((congrArg CShape.Value.toNat (readOther _ selection.candidateZero)).trans constants.2)
      declared fits ((congrArg CShape.Value.toNat (readOther _ selection.candidateModulus)).trans
        initialModulus) factor result
  have dispatched := Circuit.ifBitStoreRecord_store
    (.wordBitGet refs.modulus (Fin.last width)) (oddBranch (model := model) refs)
    (even refs) (oddStep refs) (evenStep refs) initial
  change (Circuit.ifBitStoreRecord (.wordBitGet refs.modulus (Fin.last width))
    (oddBranch (model := model) refs) (even refs) (oddStep refs) (evenStep refs) initial).1.read
    (read refs.output) = _ at present
  rw [dispatched] at present
  split at present
  · have oddDispatched := Circuit.ifBitStoreRecord_store (.first (.second refs.parameter))
      (early (model := model) refs) (recoveredOrder refs) (earlyStep refs) (recoveredStep refs)
      initial
    change (Circuit.ifBitStoreRecord (.first (.second refs.parameter))
      (early (model := model) refs) (recoveredOrder refs) (earlyStep refs) (recoveredStep refs)
      initial).1.read (read refs.output) = _ at present
    rw [oddDispatched] at present
    split at present
    · exact afterCandidate (initial.applyOp (loadEarly refs))
        (fun other free => Store.read_applyOp_of_not_mem_storageKeys
          initial (loadEarly refs) other free) present
    · let recovered := (orderPrefixStep (model := model) refs initial).1
      let checked := (orderCheckStep (model := model) refs recovered).1
      have checkedDispatched := Circuit.ifBitStoreRecord_store (read refs.accepted)
        (halfOrder (model := model) refs) (reject refs) (halfOrderStep refs) (rejectStep refs)
        checked
      change (Circuit.ifBitStoreRecord (read refs.accepted) (halfOrder (model := model) refs)
        (reject refs) (halfOrderStep refs) (rejectStep refs) checked).1.read (read refs.output) =
        .optionSome (.unsignedWord factor) at present
      rw [checkedDispatched] at present
      split at present
      · let powered := (powerPrefixStep (model := model) refs checked).1
        have prefixRead {shape : CShape} (other : CInputRef ctx shape)
            (free : freeRead (prefixKeys refs) other) : recovered.read other = initial.read other :=
          prefix_read_other (model := model) refs initial other (free _ (by simp [prefixKeys]))
            (free _ (by simp [prefixKeys])) (free _ (by simp [prefixKeys]))
        have guardRead {shape : CShape} (other : CInputRef ctx shape)
            (free : freeRead (guardKeys refs) other) : checked.read other = recovered.read other :=
          orderCheck_read_other (model := model) refs recovered other (free _ (by simp [guardKeys]))
            (free _ (by simp [guardKeys])) (free _ (by simp [guardKeys]))
        have one := (congrArg CShape.Value.toNat
          ((powerPrefix_read_other (model := model) refs checked (read refs.one)
            power.halfOne power.powerOne).trans
            ((guardRead (read refs.one) route.guardOne).trans
              (prefixRead (read refs.one) route.prefixOne)))).trans constants.1
        have zero := (congrArg CShape.Value.toNat
          ((powerPrefix_read_other (model := model) refs checked (read refs.zero)
            power.halfZero power.powerZero).trans
            ((guardRead (read refs.zero) route.guardZero).trans
              (prefixRead (read refs.zero) route.prefixZero)))).trans constants.2
        have modulus := (congrArg CShape.Value.toNat
          ((powerPrefix_read_other (model := model) refs checked refs.modulus
            power.halfModulus power.powerModulus).trans
            ((guardRead refs.modulus route.guardModulus).trans
              (prefixRead refs.modulus route.prefixModulus)))).trans initialModulus
        exact select_sound (model := model) refs powered verified selection divisionCandidate
          resultAccepted one zero declared fits modulus factor present
      · rw [rejected (model := model)] at present
        cases present
  · exact afterCandidate (literalStep (model := model) refs.candidate 2 initial).1
      (fun other free => ConstantWord.constantWord_fold_read_other (model := model) refs.candidate
        (List.ofFn (ConstantWord.constantBits (width + 1) 2)) other free initial) present

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
