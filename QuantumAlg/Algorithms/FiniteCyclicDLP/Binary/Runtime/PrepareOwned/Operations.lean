/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Query
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Control
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Bit

/-! # The actual paid preparation scans every compiled slot once and charges its own word work -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderPreparation.Runtime Gate.ClassicalMask

noncomputable section

private lemma range_singlePass {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {alloc : Bool} (count : Nat) (body : Fin count → Circuit model ctx ctx alloc)
    (closed : ∀ index, SinglePass (body index)) : SinglePass (Circuit.forRange count body) := by
  induction count with
  | zero => trivial
  | succ count ih => exact ⟨closed 0, ih _ (fun index => closed index.succ)⟩

private lemma literal_singlePass {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (dest : CWriteRef ctx (.unsignedWord width))
    (value : Nat) (alloc : Bool) :
    SinglePass (ConstantWord.circuit (model := model) dest value alloc) := by
  have fold (bits : List Bool) : SinglePass (ConstantWord.fold (model := model) dest bits alloc) :=
    by
      induction bits with
      | nil => trivial
      | cons bit tail ih =>
        have head : SinglePass (ConstantWord.append (model := model) dest bit alloc) := by
          cases bit <;> exact ⟨True.intro, True.intro⟩
        exact ⟨head, ih⟩
  exact fold (List.ofFn (ConstantWord.constantBits width value))

private lemma remainder_singlePass {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (scratch : GapScratch ctx width)
    (input expected : CInputRef ctx (.unsignedWord (width + 1)))
    (exponent : Nat) (fits : exponent ≤ width) (alloc : Bool) :
    SinglePass (checkRemainder (model := model) scratch input expected exponent fits alloc) :=
  ⟨literal_singlePass (model := model) scratch.limit (2 ^ exponent) alloc,
    ⟨True.intro, True.intro⟩⟩

private lemma suffix_singlePass {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width slots : Nat}
    (dest : Fin (slots + 1) → CWriteRef ctx (.unsignedWord width))
    (steps : Nat) (fits : steps ≤ slots) (alloc : Bool) :
    SinglePass (suffixSteps (model := model) dest steps fits alloc) := by
  induction steps with
  | zero => trivial
  | succ steps ih => exact ⟨ih _, True.intro⟩

private lemma layer_singlePass {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    SinglePass (layerCode (oracles := oracles) (width := width) tree) := by
  induction tree with
  | empty _ => trivial
  | leaf selected target qubit =>
    cases selected <;> exact ⟨True.intro, True.intro⟩
  | pair separate first second left right => exact ⟨left, right⟩

private lemma slot_singlePass {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (bank : Bank ctx width) (pair : SlotPair width) :
    SinglePass (paidSlot (oracles := oracles) bank.scratch (readWord bank.order)
      (readWord bank.zero) (readWord bank.one) bank.suffix (readWord bank.oneBit)
      bank.position bank.qubit pair.1 pair.2.val pair.2.property (bank.openRotation pair)
      false) := by
  unfold paidSlot slotSelector selectorTail checkLowest checkGap
  refine ⟨⟨remainder_singlePass _ _ _ _ _ false, ⟨⟨True.intro, True.intro⟩,
    ⟨remainder_singlePass _ _ _ _ _ false, True.intro⟩⟩⟩, ?_⟩
  simp only [gapCode, placedOpenRotation, openRotation, openRotationStart, openRotationTail,
    rotation, Circuit.ownedLayoutView, SinglePass, and_self]

private lemma bank_singlePass {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (bank : Bank ctx width) :
    SinglePass (bank.circuit (oracles := oracles)) := by
  let model := BankModel width oracles
  have constants : SinglePass (bank.constants (oracles := oracles)) :=
    ⟨literal_singlePass (model := model) bank.zero 0 false,
      ⟨literal_singlePass (model := model) bank.one 1 false,
        literal_singlePass (model := model) bank.oneBit 1 false⟩⟩
  have scan : SinglePass (suffixScan (model := model) (readWord bank.order) bank.suffix false) :=
    ⟨True.intro, suffix_singlePass (model := model) bank.suffix width le_rfl false⟩
  have initial : SinglePass (Circuit.forRange (width + 1)
      (bank.initialXSlot (oracles := oracles))) := by
    apply range_singlePass
    intro index
    unfold Bank.initialXSlot prefixSelector checkLowest prefixGate
    exact ⟨⟨remainder_singlePass _ _ _ _ _ false,
      ⟨⟨True.intro, True.intro⟩, range_singlePass 4 _ (fun _ => True.intro)⟩⟩,
      ⟨True.intro, True.intro⟩⟩
  have hadamards : SinglePass (bank.lowHadamards.circuit (oracles := oracles)
      (width := width + 1)) :=
    layer_singlePass (allocatedTree bank.lowHadamards.target bank.lowHadamards.cells
      bank.lowHadamards.distinct)
  let child (pair : SlotPair width) :=
    paidSlot (oracles := oracles) bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit
      pair.1 pair.2.val pair.2.property (bank.openRotation pair) false
  have gapList (positions : List (SlotPair width)) :
      SinglePass (slotFold (oracles := oracles) child positions) := by
    induction positions with
    | nil => trivial
    | cons head tail ih => exact ⟨slot_singlePass bank head, ih⟩
  exact ⟨⟨constants, scan⟩, ⟨initial, ⟨hadamards, gapList (slotPairs width)⟩⟩⟩

universe u

/-- The actual true two-bank program emits no more word instructions than its independent size
allowance. Allocators and the physical H/CNOT/rotation operations carry no native word charge. -/
lemma prepareOwned_operations_le (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum} (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (prepareOwned geometry G before after key owned order fits).Path) :
    operationWork (prepareOwned geometry G before after key owned order fits) path ≤
      ownedPreparationSize geometry := by
  let code := prepareOwned geometry G before after key owned order fits
  have closed : SinglePass code := by
    unfold code prepareOwned withCellsWithQuantumWires
    refine withCellsWithQuantumWiresFrom_property (model := geometry.model G)
      (Transport.id caller) rfl (prepareOwnedShapes geometry) _ (fun _ _ circuit =>
        SinglePass circuit) (fun _ _ _ _ _ _ bodyClosed => bodyClosed) ?_
    intro inner cells distinct lift separated same extension
    let front := ownedWorkspacePrefix extension ++ before
    let entry := openedEntry geometry before after key owned extension
    let opened := scopeOfPhases geometry front after key entry
    let work := allocateOpenedWorkspace geometry before after key owned cells distinct lift
      separated extension
    let placement := placePhaseBanks opened work.leftCells work.rightCells work.leftDistinct
      work.rightDistinct fits (leftQubits geometry front after key entry)
      (rightQubits geometry front after key entry) work.apart
    let borrowed := (lift.compose (viewTransport opened.view)).liftInput order
    let child := twoBankPreparation (oracles := geometry.oracleModel) placement borrowed
    have both : SinglePass child := ⟨⟨True.intro, True.intro⟩,
      ⟨bank_singlePass _, bank_singlePass _⟩⟩
    change SinglePass (pairCode opened.view placement borrowed (ClassicalFiniteGroupOracle.model G))
    exact ⟨both, True.intro⟩
  exact (operationWork_le_size code closed path).trans
    (prepareOwned_size geometry G before after key owned order fits)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
