/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Selection
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Size.Raw
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Power
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Size
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size.Bounds
import QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Size of the independent known-order recovery protocol -/

namespace QuantumAlg.FiniteCyclicDLP.OrderRecovery.Native

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines
open ClassicalRoutines.FiniteCyclicDLP

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {oracles : OracleModel}
  {ctx : RuntimeCtx .quantum} (P : KnownOrderProblem G)

private lemma native_power_size {width : Nat}
    (candidate : CInputRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    (powerCheck (oracles := oracles) P candidate flag).size ≤ 6 * width + 5 := by
  have scan : (powerScan (oracles := oracles) P candidate flag).size ≤
      1 + width * (5 + 1) :=
    Circuit.forRange_size_le width 5
      (fun bit => powerStep (oracles := oracles) P (.wordBitGet candidate bit) flag)
      (fun _ => le_rfl)
  have first : (resetQuery (oracles := oracles) P flag).size = 1 := rfl
  have last : (targetEqualityQuery (oracles := oracles) P flag).size = 1 := rfl
  rw [powerCheck, Circuit.circuit_seq_size, Circuit.circuit_seq_size, first, last]
  omega

private lemma native_try_size
    (spec : ModulusSpec (OrderPreparation.width P))
    (input : CInputRef ctx
      (.fixedVector (OrderPreparation.width P + OrderPreparation.width P) (.finite 2)))
    (selector : FirstAccepted.Refs ctx (OrderPreparation.width P)) :
    (selectAttempt (oracles := oracles) P spec input selector).size ≤
      26 * OrderPreparation.width P + 250 := by
  unfold selectAttempt withAttempt
  refine (withCells_size_le (model := recoveryModel P oracles) ctx
    (attemptShapes (OrderPreparation.width P)) _
    (26 * OrderPreparation.width P + 244) ?_).trans ?_
  · intro inner cells _distinct transport _separate
    let refs := attemptRefs cells
    let candidate := CInputRef.storage refs.candidate.toCStorageRef
    let eligible := CInputRef.storage refs.acceptedCandidate.toCStorageRef
    let recovery := RawRecovery.Native.singleIntoCells (model := recoveryModel P oracles)
      spec (transport.liftInput input) refs.inverseSuccess refs.candidate refs.reconstruction
    let power := powerCheck (oracles := oracles) P candidate refs.powerEqualsTarget
    let acceptance := acceptanceSuffix (oracles := oracles) P refs
    let copy := FirstAccepted.circuit (model := recoveryModel P oracles)
      ⟨eligible, candidate⟩ (liftSelector selector transport)
    have raw := raw_recovery_size_le (model := recoveryModel P oracles) spec
      (transport.liftInput input) refs.inverseSuccess refs.candidate refs.reconstruction
    have check := native_power_size (oracles := oracles) P candidate refs.powerEqualsTarget
    have accepted : acceptance.size = 3 := rfl
    have copied : copy.size = 9 := Binary.Runtime.firstAccepted_size _ _
    change recovery.size ≤ _ at raw
    change power.size ≤ _ at check
    change 1 + recovery.size + (1 + power.size + (1 + acceptance.size + copy.size)) ≤ _
    omega
  · simp only [attemptShapes, List.length_cons, List.length_nil, Nat.reduceAdd]
    omega

/-- Static bound from the number of samples and width, including the trivial zero branch. -/
def recoveryCodeSize (width count : Nat) : Nat := 7 + count * (26 * width + 251)

lemma recoveryInto_size_le
    (spec : ModulusSpec (OrderPreparation.width P)) (count : Nat)
    (samples : Fin count → CInputRef ctx
      (.fixedVector (OrderPreparation.width P + OrderPreparation.width P) (.finite 2)))
    (output : CWriteRef ctx (.option (.unsignedWord (OrderPreparation.width P)))) :
    (recoveryInto (oracles := oracles) P spec count samples output).size ≤
      recoveryCodeSize (OrderPreparation.width P) count := by
  let allowance := 26 * OrderPreparation.width P + 250
  unfold recoveryInto
  refine (withCells_size_le (model := recoveryModel P oracles) ctx
    (selectorShapes (OrderPreparation.width P)) _
    (3 + count * (allowance + 1)) ?_).trans ?_
  · intro inner cells _distinct transport _separate
    let inputs := fun index => transport.liftInput (samples index)
    let refs := selectorRefs cells
    have loop := Circuit.forRange_size_le count allowance
      (fun index => selectAttempt (oracles := oracles) P spec (inputs index) refs)
      (fun index => native_try_size (oracles := oracles) P spec (inputs index) refs)
    let selected := selectionLoop (oracles := oracles) P spec count inputs refs
    have loopBound : selected.size ≤ 1 + count * (allowance + 1) := loop
    change 1 + selected.size + 1 ≤ _
    omega
  · simp only [selectorShapes, List.length_cons, List.length_nil, Nat.reduceAdd,
      recoveryCodeSize, allowance]
    have after : 26 * OrderPreparation.width P + 250 + 1 = 26 * OrderPreparation.width P + 251 :=
      rfl
    rw [after]
    omega

lemma zeroInto_size {model : ExecutionModel} [BitWord.Selected model] {width : Nat}
    {ctx : RuntimeCtx model.kind} (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (ClassicalRoutines.FiniteCyclicDLP.Trivial.Native.zeroInto (model := model) output).size = 5 :=
  rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderRecovery.Native
