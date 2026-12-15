/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Resources

/-! # Exact paid comparison coordinates of the real stored modular row -/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

private abbrev Event := Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)

private def keepClassical {model : ExecutionModel} : Resource.Event model → Bool
  | .classicalOperation _ => true
  | _ => false

/-- The ledger retains each actual paid classical operation at its own coordinate. -/
def classicalLedger (events : List (Event (oracles := oracles) (services := services))) :
    ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  ResourcePool.ofList (events.filter keepClassical)

private lemma classicalLedger_append (first second : List (Event (oracles := oracles)
    (services := services))) :
    classicalLedger (first ++ second) = classicalLedger first + classicalLedger second := by
  simp only [classicalLedger, List.filter_append, ResourcePool.ofList_append]

private lemma classicalLedger_zero (events : List (Event (oracles := oracles)
    (services := services))) (none : classicalOperations events = 0) :
    classicalLedger events = 0 := by
  induction events with
  | nil => rfl
  | cons event events earlier =>
      cases event <;> simp_all [classicalOperations, classicalLedger, keepClassical,
        Resource.Event.classicalOperationWeight]

/-- A bound on the complete trace also bounds every paid classical coordinate. -/
lemma classicalLedger_le_pool (events : List (Event (oracles := oracles)
    (services := services))) (pool : ResourcePool (.quantum AlgorithmGate.model oracles
      BitWord.model services)) (bounded : ResourcePool.ofList events ≤ pool) :
    classicalLedger events ≤ pool :=
  (Multiset.filter_le_filter (fun event => keepClassical event = true) bounded).trans
    (Multiset.filter_le _ _)

/-- One paid comparison uses two width-exact subtractions and a width-exact equality. -/
def comparisonLedger (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  ResourcePool.ofList
    (Comparison.preparationEvents (oracles := oracles) (services := services) width)

private lemma comparison_classicalLedger (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (store : Store ctx) :
    classicalLedger ((Comparison.complete layout wide physical sameWires
      source scratch.negative scratch.isZero).eventTrace
      (comparisonRecord (oracles := oracles) (services := services)
        layout wide physical sameWires source scratch store).2) =
      comparisonLedger (oracles := oracles) (services := services) width := by
  rw [(comparison_resources (oracles := oracles) (services := services)
    layout wide physical sameWires source scratch store).1, classicalLedger_append,
    classicalLedger_zero _ (native_classicalOperations physical sameWires _), add_zero]
  rfl

private lemma body_classicalLedger (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) :
    classicalLedger ((body layout wide physical sameWires offset scratch output).eventTrace
      (bodyRecord (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output store outcomes).2) =
      (2 : Nat) • comparisonLedger (oracles := oracles) (services := services) width := by
  let before := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch store
  let first := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
    before.1 outcomes.2.1
  let second := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
    first.1 outcomes.2.2.2.1
  let last := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch second.1
  change classicalLedger
    ((Comparison.complete layout wide physical sameWires scratch.thresholdRead
      scratch.negative scratch.isZero).eventTrace before.2 ++
      ((Adder.wideCode layout.adderLayout wide physical sameWires offset output).eventTrace
        first.2 ++
        ((native (oracles := oracles) physical sameWires layout.toggleFlagGates).eventTrace
          BitWord.model services ++
          ((Adder.wideCode layout.adderLayout wide physical sameWires scratch.negativeRead
            output).eventTrace second.2 ++
            (Comparison.complete layout wide physical sameWires offset scratch.negative
              scratch.isZero).eventTrace last.2)))) = _
  simp only [classicalLedger_append]
  rw [comparison_classicalLedger,
    classicalLedger_zero _ (adder_classicalOperations layout.adderLayout wide physical sameWires
      offset output separate.output_source before.1 _),
    classicalLedger_zero _ (native_classicalOperations physical sameWires _),
    classicalLedger_zero _ (adder_classicalOperations layout.adderLayout wide physical sameWires
      scratch.negativeRead output
      (fun index => by simpa only [Scratch.negativeRead, CInputRef.storageKeys, List.mem_singleton]
        using separate.output_negative index) first.1 _), comparison_classicalLedger]
  simp only [zero_add, two_nsmul]

/-- Literal width-indexed envelope of the real full stored reduction. -/
def codeClassicalBudget (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  ResourcePool.ofCounts
    [(.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width)), 6),
      (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width)), 3)]

private lemma codeClassicalBudget_formula (width : Nat) :
    let sub : Event (oracles := oracles) (services := services) :=
      .classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))
    let eq : Event (oracles := oracles) (services := services) :=
      .classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width))
    ResourcePool.ofList [sub, eq] +
      (ResourcePool.singleton sub + 2 • comparisonLedger width) = codeClassicalBudget width := by
  dsimp only
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [comparisonLedger, Comparison.preparationEvents, codeClassicalBudget,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.ofCounts_cons,
    ResourcePool.ofCounts_nil, ResourcePool.count_add, ResourcePool.count_nsmul,
    ResourcePool.count_singleton, add_zero]
  split <;> split <;> omega

/-- The actual recorded modular row never emits a classical opcode outside its literal envelope. -/
lemma code_classicalLedger_le (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    classicalLedger
      ((code layout wide physical sameWires modulus offset scratch output).eventTrace
        (codeRecord (oracles := oracles) (services := services)
          layout wide physical sameWires modulus offset scratch output store outcomes).2) ≤
      codeClassicalBudget width := by
  rcases outcomes with ⟨ignored, selected⟩
  let tested := testRecord (oracles := oracles) (services := services) modulus offset scratch store
  rw [← codeClassicalBudget_formula]
  cases selected with
  | inl zero =>
      change classicalLedger ((test modulus offset scratch).eventTrace tested.2 ++ []) ≤ _
      rw [List.append_nil, test_events]
      let inspected : ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
        ResourcePool.ofList
          [.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width)),
            .classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width))]
      let continued : ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
        ResourcePool.singleton
            (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))) +
          2 • comparisonLedger width
      change inspected ≤ inspected + continued
      exact le_add_of_nonneg_right (zero_le : 0 ≤ continued)
  | inr running =>
      let prepared := Native.step
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (allowAllocation := false) (differenceOp modulus offset scratch) tested.1
      change classicalLedger
        ((test modulus offset scratch).eventTrace tested.2 ++
          ((Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model services)
            (allowAllocation := false) (differenceOp modulus offset scratch)).eventTrace
              prepared.2 ++
            (body layout wide physical sameWires offset scratch output).eventTrace
              (bodyRecord (oracles := oracles) (services := services)
                layout wide physical sameWires offset scratch output prepared.1 running.2).2)) ≤ _
      rw [classicalLedger_append, classicalLedger_append, body_classicalLedger layout wide physical
        sameWires offset scratch output separate, test_events, Native.leaf_eventTrace]
      exact le_rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
