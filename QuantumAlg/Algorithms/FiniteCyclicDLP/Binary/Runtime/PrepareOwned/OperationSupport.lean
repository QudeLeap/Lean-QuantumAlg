/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.OperationSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Query
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Control
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Bit

/-! # Native word coordinates of the paid two-bank preparation -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderPreparation.Runtime Gate.ClassicalMask

noncomputable section

private def preparationLabels (width : Nat) : List Resource.ClassicalOpLabel :=
  [
    .wordUnary .copy (width + 1),
    .wordUnary .shiftRight (width + 1),
    .wordUnary .shiftLeft (width + 1),
    .wordUnary .increment (width + 1),
    .wordUnary .shiftLeft 1,
    .wordUnary .increment 1,
    .wordBinary .remainder (width + 1),
    .wordBinary .equal (width + 1),
    .wordResize (width + 1) 1,
    .wordBinary .equal 1,
    .bit .not,
    .bit .and
  ]

private def PreparationOps (width : Nat) {model : ExecutionModel} [BitWord.Selected model]
    {pre post : RuntimeCtx model.kind} {alloc : Bool}
    (code : Circuit model pre post alloc) : Prop :=
  OperationSyntax (fun evt =>
    evt ∈ (preparationLabels width).map (BitWord.selectedCoordinate (execution := model)))
    code

private lemma prepInstruction {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {input output : CShape} {width : Nat}
    (op : ClassicalOp input output ctx ctx) (alloc : Bool)
    (label : op.label ∈ preparationLabels width) :
    PreparationOps width (BitWord.instruction (execution := model) op alloc) :=
  instruction_operationSyntax _ op alloc (List.mem_map_of_mem label)

private lemma range_preparationOps {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {alloc : Bool} {width : Nat}
    (count : Nat) (body : Fin count → Circuit model ctx ctx alloc)
    (closed : ∀ index, PreparationOps width (body index)) :
    PreparationOps width (Circuit.forRange count body) := by
  induction count with
  | zero => exact True.intro
  | succ count ih => exact ⟨closed 0, ih _ (fun index => closed index.succ)⟩

private lemma constant_preparationOps {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {bits width : Nat}
    (destination : CWriteRef ctx (.unsignedWord bits)) (value : Nat) (alloc : Bool)
    (shift : .wordUnary .shiftLeft bits ∈ preparationLabels width)
    (increment : .wordUnary .increment bits ∈ preparationLabels width) :
    PreparationOps width (ConstantWord.circuit (model := model) destination value alloc) := by
  have fold (digits : List Bool) :
      PreparationOps width (ConstantWord.fold (model := model) destination digits alloc) := by
    induction digits with
    | nil => exact True.intro
    | cons bit rest later =>
      have head : PreparationOps width
          (ConstantWord.append (model := model) destination bit alloc) := by
        cases bit
        · exact ⟨prepInstruction _ alloc shift, True.intro⟩
        · exact ⟨prepInstruction _ alloc shift, prepInstruction _ alloc increment⟩
      exact ⟨head, later⟩
  exact fold (List.ofFn (ConstantWord.constantBits bits value))

private lemma fullWordConstant_preparationOps {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (destination : CWriteRef ctx (.unsignedWord (width + 1))) (value : Nat) (alloc : Bool) :
    PreparationOps width (ConstantWord.circuit (model := model) destination value alloc) :=
  constant_preparationOps destination value alloc (by simp [preparationLabels])
    (by simp [preparationLabels])

private lemma remainder_preparationOps {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (scratch : GapScratch ctx width)
    (input expected : CInputRef ctx (.unsignedWord (width + 1)))
    (exponent : Nat) (fits : exponent ≤ width) (alloc : Bool) :
    PreparationOps width (checkRemainder (model := model) scratch input expected exponent fits
      alloc) := by
  refine ⟨fullWordConstant_preparationOps scratch.limit _ alloc, ⟨?_, ?_⟩⟩
  · apply prepInstruction
    change Resource.ClassicalOpLabel.wordBinary .remainder (width + 1) ∈ _
    simp [preparationLabels]
  · apply prepInstruction
    change Resource.ClassicalOpLabel.wordBinary .equal (width + 1) ∈ _
    simp [preparationLabels]

private lemma suffix_preparationOps {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width slots : Nat}
    (destination : Fin (slots + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (steps : Nat) (fits : steps ≤ slots) (alloc : Bool) :
    PreparationOps width (suffixSteps (model := model) destination steps fits alloc) := by
  induction steps with
  | zero => exact True.intro
  | succ steps ih =>
    refine ⟨ih _, ?_⟩
    apply prepInstruction
    change Resource.ClassicalOpLabel.wordUnary .shiftRight (width + 1) ∈ _
    simp [preparationLabels]

private lemma layer_preparationOps {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    PreparationOps width (layerCode (oracles := oracles) (width := width + 1) tree) := by
  induction tree with
  | empty _ => exact True.intro
  | leaf selected target qubit => cases selected <;> exact ⟨True.intro, True.intro⟩
  | pair _ _ _ left right => exact ⟨left, right⟩

private lemma slot_preparationOps {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (bank : Bank ctx width) (pair : SlotPair width) :
    PreparationOps width (paidSlot (oracles := oracles) bank.scratch (readWord bank.order)
      (readWord bank.zero) (readWord bank.one) bank.suffix (readWord bank.oneBit)
      bank.position bank.qubit pair.1 pair.2.val pair.2.property (bank.openRotation pair)
      false) := by
  unfold paidSlot slotSelector selectorTail checkLowest checkGap suffixBit
  refine ⟨⟨remainder_preparationOps _ _ _ _ _ false, ⟨⟨?_, ?_⟩,
    ⟨remainder_preparationOps _ _ _ _ _ false, ?_⟩⟩⟩, ?_⟩
  · apply prepInstruction
    change Resource.ClassicalOpLabel.wordResize (width + 1) 1 ∈ _
    simp [preparationLabels]
  · apply prepInstruction
    change Resource.ClassicalOpLabel.wordBinary .equal 1 ∈ _
    simp [preparationLabels]
  · apply prepInstruction
    change Resource.ClassicalOpLabel.bit .and ∈ _
    simp [preparationLabels]
  · simp only [gapCode, placedOpenRotation, openRotation, openRotationStart, openRotationTail,
      rotation, Circuit.ownedLayoutView, OperationSyntax, and_self]

private lemma bank_preparationOps {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (bank : Bank ctx width) :
    PreparationOps width (bank.circuit (oracles := oracles)) := by
  let model := BankModel width oracles
  have constants : PreparationOps width (bank.constants (oracles := oracles)) :=
    ⟨fullWordConstant_preparationOps (model := model) bank.zero 0 false,
      ⟨fullWordConstant_preparationOps (model := model) bank.one 1 false,
        constant_preparationOps (model := model) bank.oneBit 1 false
          (by simp [preparationLabels]) (by simp [preparationLabels])⟩⟩
  have scan : PreparationOps width (suffixScan (model := model) (readWord bank.order)
      bank.suffix false) := by
    refine ⟨?_,
      suffix_preparationOps (model := model) (width := width) bank.suffix width le_rfl false⟩
    apply prepInstruction
    change Resource.ClassicalOpLabel.wordUnary .copy (width + 1) ∈ _
    simp [preparationLabels]
  have initial : PreparationOps width (Circuit.forRange (width + 1)
      (bank.initialXSlot (oracles := oracles))) := by
    apply range_preparationOps
    intro index
    unfold Bank.initialXSlot prefixSelector checkLowest prefixGate suffixBit
    refine ⟨⟨remainder_preparationOps _ _ _ _ _ false,
      ⟨⟨?_, ?_⟩, range_preparationOps 4 _ ?_⟩⟩, ⟨True.intro, True.intro⟩⟩
    · apply prepInstruction
      change Resource.ClassicalOpLabel.wordResize (width + 1) 1 ∈ _
      simp [preparationLabels]
    · apply prepInstruction
      change Resource.ClassicalOpLabel.wordBinary .equal 1 ∈ _
      simp [preparationLabels]
    · intro ix
      fin_cases ix <;> apply prepInstruction <;>
        simp [prefixBitOp, ClassicalOp.label, preparationLabels]
  have hadamards : PreparationOps width (bank.lowHadamards.circuit (oracles := oracles)
      (width := width + 1)) :=
    layer_preparationOps (allocatedTree bank.lowHadamards.target bank.lowHadamards.cells
      bank.lowHadamards.distinct)
  let child (pair : SlotPair width) :=
    paidSlot (oracles := oracles) bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit
      pair.1 pair.2.val pair.2.property (bank.openRotation pair) false
  have gaps (positions : List (SlotPair width)) :
      PreparationOps width (slotFold (oracles := oracles) child positions) := by
    induction positions with
    | nil => exact True.intro
    | cons head tail ih => exact ⟨slot_preparationOps bank head, ih⟩
  exact ⟨⟨constants, scan⟩, ⟨initial, ⟨hadamards, gaps (slotPairs width)⟩⟩⟩

universe u

/-- The two-bank preparation has only the listed word operations
and no preparations or measurements. -/
private lemma prepareOwned_fixedWireCertificate
    (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum} (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    PreparationOps geometry.orderWidth (prepareOwned geometry G before after key owned order fits)
    := by
  unfold prepareOwned withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_property (model := geometry.model G)
    (Transport.id caller) rfl (prepareOwnedShapes geometry) _ (fun _ _ circuit =>
      PreparationOps geometry.orderWidth circuit) (fun _ _ _ _ _ _ bodyClosed => bodyClosed) ?_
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
  have both : PreparationOps geometry.orderWidth child := by
    refine ⟨⟨?_, ?_⟩, ⟨bank_preparationOps _, bank_preparationOps _⟩⟩
    · apply prepInstruction
      change Resource.ClassicalOpLabel.wordUnary .copy (geometry.orderWidth + 1) ∈ _
      simp [preparationLabels]
    · apply prepInstruction
      change Resource.ClassicalOpLabel.wordUnary .copy (geometry.orderWidth + 1) ∈ _
      simp [preparationLabels]
  change PreparationOps geometry.orderWidth
    (pairCode opened.view placement borrowed (ClassicalFiniteGroupOracle.model G))
  exact ⟨both, True.intro⟩

/-- The paid pair runs on the already owned bank
and performs no fresh preparation or measurement. -/
lemma prepareOwned_fixedWireEvents (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum} (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (prepareOwned geometry G before after key owned order fits).Path) :
    let pool := (prepareOwned geometry G before after key owned order fits).resourcePool path
    (∀ coordinate, .classicalOperation coordinate ∈ pool →
      coordinate ∈ (preparationLabels geometry.orderWidth).map
        (BitWord.selectedCoordinate (execution := geometry.model G))) ∧
    (∀ dimension, ResourcePool.count (.preparation dimension) pool = 0) ∧
    (∀ dimension, ResourcePool.count (.measurement dimension) pool = 0) := by
  let code := prepareOwned geometry G before after key owned order fits
  have closed := prepareOwned_fixedWireCertificate geometry G before after key owned order fits
  have actual := operation_events_allowed code _ closed path
  exact ⟨fun coordinate => actual (.classicalOperation coordinate),
    fun dimension => Multiset.count_eq_zero.mpr (actual (.preparation dimension)),
    fun dimension => Multiset.count_eq_zero.mpr (actual (.measurement dimension))⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
