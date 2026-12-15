/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.NativeAccounting
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size.Bound
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static allowance for both complete paid preparation trees -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime Gate.ClassicalMask ClassicalRoutines

noncomputable section

private lemma layer_partition_size {oracles : OracleModel} {width : Nat}
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
    (wires : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) :
    (layerCode (oracles := oracles) (width := width)
      (partitionTree leaves frame keys wires)).size ≤ 6 * leaves.length + 1 := by
  induction leaves with
  | nil => exact le_rfl
  | cons leaf leaves ih =>
    simp only [partitionTree, List.length_cons]
    have left : (layerCode (oracles := oracles) (width := width) leaf.tree).size ≤ 5 := by
      unfold Leaf.tree
      generalize leaf.form.select leaf.input = chosen
      cases chosen <;> exact (by decide : (4 : Nat) ≤ 5)
    change 1 + (layerCode (oracles := oracles) (width := width) leaf.tree).size + _ ≤ _
    refine (Nat.add_le_add (Nat.add_le_add_left left 1) (ih _ _)).trans ?_
    omega

private lemma hadamard_layer_size {oracles : OracleModel} {width count : Nat}
    {ctx : RuntimeCtx .quantum} (controls : PrefixHadamards ctx count) :
    (controls.circuit (oracles := oracles) (width := width)).size ≤ 6 * count + 3 := by
  unfold PrefixHadamards.circuit
  rw [Circuit.circuit_ownedLayoutView_size, Circuit.circuit_embed_size]
  let leaves := allocatedLeaves controls.target controls.cells
  let frame := allocatedFrame controls.target controls.cells
  have covers := allocatedPartition_covers controls.target controls.cells controls.distinct
  have keys := (covers.map RuntimeEntry.key).nodup_iff.mpr controls.target.slicedContext.keysNodup
  have wires := (((covers.flatMap_right RuntimeEntry.quantumWires).map
    QuantumWire.identity).nodup_iff.mpr controls.target.slicedContext.identitiesNodup)
  have tree := layer_partition_size (oracles := oracles) (width := width) leaves frame keys wires
  change _ ≤ 6 * (allocatedLeaves controls.target controls.cells).length + 1 at tree
  rw [allocatedLeaves_length] at tree
  change 1 + (1 + (layerCode (oracles := oracles) (width := width)
    (partitionTree (allocatedLeaves controls.target controls.cells)
      (allocatedFrame controls.target controls.cells) keys wires)).size) ≤ _
  refine (Nat.add_le_add_left (Nat.add_le_add_left tree 1) 1).trans ?_
  omega

private lemma suffixSteps_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width slots : Nat}
    (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord width))
    (steps : Nat) (fits : steps ≤ slots) (allowAllocation : Bool) :
    (suffixSteps (model := model) suffix steps fits allowAllocation).size = 2 * steps + 1 := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    unfold suffixSteps
    rw [Circuit.circuit_seq_size, ih]
    change 1 + (2 * steps + 1) + 1 = _
    omega

private lemma literalConstant_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (output : CWriteRef ctx (.unsignedWord width)) (constant : Nat) (alloc : Bool) :
    (ConstantWord.circuit (model := model) output constant alloc).size = 4 * width + 1 := by
  have fold (bits : List Bool) :
      (ConstantWord.fold (model := model) output bits alloc).size = 4 * bits.length + 1 := by
    induction bits with
    | nil => rfl
    | cons bit tail ih =>
      have step : (ConstantWord.append (model := model) output bit alloc).size = 3 := by
        cases bit <;> rfl
      change 1 + (ConstantWord.append (model := model) output bit alloc).size +
        (ConstantWord.fold (model := model) output tail alloc).size = _
      rw [step, ih, List.length_cons]
      omega
  simpa only [ConstantWord.circuit, List.length_ofFn] using
    fold (List.ofFn (ConstantWord.constantBits width constant))

private lemma castLayout_storedSize {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {first second : QuantumLayout count}
    (word : UnitaryCircuit gates oracles first) (same : first = second) :
    (word.castLayout same).size = word.size := by
  cases same
  rfl

private lemma remainder_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (scratch : GapScratch ctx width)
    (input expected : CInputRef ctx (.unsignedWord (width + 1)))
    (exponent : Nat) (fits : exponent ≤ width) (allowAllocation : Bool) :
    (checkRemainder (model := model) scratch input expected exponent fits allowAllocation).size =
      4 * (width + 1) + 5 := by
  let loader := ConstantWord.circuit (model := model) scratch.limit (2 ^ exponent)
    allowAllocation
  change 1 + loader.size + (1 + 1 + 1) = _
  have constant : loader.size = 4 * (width + 1) + 1 :=
    literalConstant_size (model := model) scratch.limit (2 ^ exponent) allowAllocation
  omega

private lemma initialX_size {oracles : OracleModel} {width : Nat} {ctx : RuntimeCtx .quantum}
    (bank : Bank ctx width) (index : Fin (width + 1)) :
    (bank.initialXSlot (oracles := oracles) index).size ≤ 4 * (width + 1) + 25 := by
  unfold Bank.initialXSlot prefixSelector checkLowest
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    remainder_size, Circuit.circuit_embed_size]
  change 1 + (1 + (4 * (width + 1) + 5) + (1 + 3 + 9)) + (1 + 4) ≤ _
  omega

private lemma gapHadamards_size {oracles : OracleModel} {degree : Nat}
    {ctx : RuntimeCtx .quantum} (position : Fin degree ↪ Fin ctx.systemCount)
    (qubit : ∀ bit, (ctx.quantumLayout.wire (position bit)).dimension = 2)
    (lower upper : Fin degree) (ordered : lower < upper) :
    (gapHadamards (oracles := oracles) position qubit lower upper ordered).size ≤
      2 + 32 * degree := by
  unfold gapHadamards
  rw [UnitaryCircuit.unitaryCircuit_indexedProduct_size]
  have total : (∑ _index : Fin (upper.val - lower.val), (32 : Nat)) ≤ 32 * degree := by
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have below := upper.isLt
    have gapLe : upper.val - lower.val ≤ degree := by omega
    exact Nat.mul_le_mul_right 32 gapLe |>.trans_eq (Nat.mul_comm _ _)
  refine Nat.add_le_add_left ((Finset.sum_le_sum (fun index _ => ?_)).trans total) 2
  unfold openHadamard
  rw [UnitaryCircuit.unitaryCircuit_placeAt_size]
  have pair (first second : UnitaryOperator (Qubits 1)) :
      (Gate.OpenControl.parallelPair oracles first second).size = 3 := by
    unfold Gate.OpenControl.parallelPair
    rw [castLayout_storedSize]
    rfl
  unfold Gate.OpenControl.hadamard
  simp only [UnitaryCircuit.unitaryCircuit_macroCall_size, UnitaryCircuit.unitaryCircuit_seq_size,
    pair]
  exact (by decide : (11 : Nat) ≤ 32)

private def gapSlotSize (width : Nat) : Nat := 128 + 40 * (width + 1)

private lemma gap_slot_size {oracles : OracleModel} {width : Nat} {ctx : RuntimeCtx .quantum}
    (bank : Bank ctx width) (pair : SlotPair width) :
    (paidSlot (oracles := oracles) bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit
      pair.1 pair.2.val pair.2.property (bank.openRotation pair) false).size ≤
      gapSlotSize width := by
  have hadamard := gapHadamards_size (oracles := oracles) bank.position bank.qubit pair.1
    pair.2.val pair.2.property
  unfold paidSlot slotSelector selectorTail checkLowest checkGap
  simp only [Circuit.circuit_seq_size, remainder_size, Circuit.circuit_embed_size]
  unfold gapCode
  simp only [Circuit.circuit_ifBit_size, Circuit.circuit_seq_size, Circuit.circuit_unitary_size,
    AlgorithmGate.Ratio.includeWord_size]
  change 1 + (1 + (4 * (width + 1) + 5) + (1 + 3 + (1 + (4 * (width + 1) + 5) + 1))) +
    (1 + (1 + (1 + (1 + 1 + 17) + (1 + _)) + 1)) ≤ gapSlotSize width
  unfold gapSlotSize
  omega

private lemma fold_slots_size {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (bound : Nat)
    (body : SlotPair width →
      Circuit (.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model)
        ctx ctx false) (bounded : ∀ pair, (body pair).size ≤ bound)
    (slots : List (SlotPair width)) :
    (slotFold body slots).size ≤ 1 + slots.length * (bound + 1) := by
  induction slots with
  | nil =>
    change (1 : Nat) ≤ 1 + 0 * (bound + 1)
    simp
  | cons head tail ih =>
    change 1 + (body head).size + (slotFold (oracles := oracles) body tail).size ≤
      1 + (tail.length + 1) * (bound + 1)
    have amount : (tail.length + 1) * (bound + 1) =
        tail.length * (bound + 1) + (bound + 1) := Nat.succ_mul _ _
    rw [amount]
    have first := bounded head
    omega

private def bankSize (width : Nat) : Nat :=
  30 + 16 * (width + 1) + (width + 1) * (4 * (width + 1) + 26) +
    (slotPairs width).length * (gapSlotSize width + 1)

private lemma bank_size {oracles : OracleModel} {width : Nat} {ctx : RuntimeCtx .quantum}
    (bank : Bank ctx width) : (bank.circuit (oracles := oracles)).size ≤ bankSize width := by
  have x := Circuit.forRange_size_le (width + 1) (4 * (width + 1) + 25)
    (bank.initialXSlot (oracles := oracles)) (initialX_size bank)
  have h := hadamard_layer_size (oracles := oracles) (width := width + 1) bank.lowHadamards
  have gaps : (paidGapSlots (oracles := oracles) bank.scratch (readWord bank.order)
      (readWord bank.zero) (readWord bank.one) bank.suffix (readWord bank.oneBit)
      bank.position bank.qubit bank.openRotation false).size ≤
        1 + (slotPairs width).length * (gapSlotSize width + 1) := by
    unfold paidGapSlots
    exact fold_slots_size (gapSlotSize width) _ (gap_slot_size bank) (slotPairs width)
  let gates := AlgorithmGate.Ratio.model 1 (width + 1)
  let m := ExecutionModel.quantum gates oracles BitWord.model
  let constants := bank.constants (oracles := oracles)
  let scan := suffixScan (model := m) (readWord bank.order) bank.suffix false
  have three : constants.size = 8 * (width + 1) + 9 := by
    change 1 + (ConstantWord.circuit (model := m) bank.zero 0 false).size +
      (1 + (ConstantWord.circuit (model := m) bank.one 1 false).size +
        (ConstantWord.circuit (model := m) bank.oneBit 1 false).size) = _
    rw [literalConstant_size, literalConstant_size, literalConstant_size]
    omega
  have scanSize : scan.size = 2 * width + 3 := by
    change 1 + 1 + (suffixSteps (model := m) bank.suffix width le_rfl false).size = _
    rw [suffixSteps_size]
    omega
  let xStage := Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))
  let hStage := bank.lowHadamards.circuit (oracles := oracles) (width := width + 1)
  let gapStage := paidGapSlots (oracles := oracles) bank.scratch (readWord bank.order)
    (readWord bank.zero) (readWord bank.one) bank.suffix (readWord bank.oneBit)
    bank.position bank.qubit bank.openRotation false
  change xStage.size ≤ 1 + (width + 1) * (4 * (width + 1) + 26) at x
  change hStage.size ≤ _ at h
  change gapStage.size ≤ _ at gaps
  change 1 + (1 + constants.size + scan.size) +
    (1 + xStage.size + (1 + hStage.size + gapStage.size)) ≤ bankSize width
  unfold bankSize
  rw [three, scanSize]
  omega

private lemma pair_size {oracles : OracleModel} {width : Nat}
    {outer viewed left right : RuntimeCtx .quantum}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (view : OwnedLayoutView outer viewed) (placement : BankPlacement separate first second viewed)
    (borrowed : CInputRef viewed (.unsignedWord (width + 1))) (services : ClassicalOracleModel) :
    (pairCode (oracles := oracles) view placement borrowed services).size ≤
      10 + 2 * bankSize width := by
  unfold pairCode keepService servicePair twoBankPreparation bankCopies
  simp only [Circuit.circuit_ownedLayoutView_size, Circuit.circuit_embed_size,
    Circuit.circuit_parallelQuantum_size, Circuit.circuit_seq_size]
  have firstSize := bank_size (oracles := oracles) first
  have secondSize := bank_size (oracles := oracles) second
  change 1 + (1 + (1 + (1 + (1 + 1 + 1) + (1 + (1 +
    (first.circuit (oracles := oracles)).size + (second.circuit (oracles := oracles)).size))) +
    1)) ≤ _
  omega

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private def ownedPreparationSize : Nat :=
  (prepareOwnedShapes geometry).length + 10 + 2 * bankSize geometry.orderWidth

/-- Both complete paid bank syntax trees count, as do the physical view and real workspaces. -/
lemma prepareOwned_size {caller : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    (prepareOwned geometry G before after key owned order fits).size ≤
      ownedPreparationSize geometry := by
  unfold prepareOwned ownedPreparationSize withCellsWithQuantumWires
  refine (withCellsWithQuantumWiresFrom_size_le (model := geometry.model G)
    (Transport.id caller) rfl (prepareOwnedShapes geometry)
    (10 + 2 * bankSize geometry.orderWidth) _ ?_).trans ?_
  · intro inner cells distinct lift separate same extension
    unfold prepareOwnedBody
    dsimp only
    apply pair_size
  · omega


end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
