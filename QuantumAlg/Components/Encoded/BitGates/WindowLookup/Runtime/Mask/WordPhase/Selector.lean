/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Transport
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Semantics

/-! # Transport complete recorded computations through the same physical selector -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace FixedLookup

noncomputable section

variable {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}

private abbrev Program (services : ClassicalOracleModel) (ctx : RuntimeCtx .quantum) :=
  Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false

private lemma cast_mul {a b : Register} (same : a = b) (x y : UnitaryOperator a) :
    cast (congrArg UnitaryOperator same) (x * y) =
      cast (congrArg UnitaryOperator same) x * cast (congrArg UnitaryOperator same) y := by
  cases same
  rfl

private lemma cast_one {a b : Register} (same : a = b) :
    cast (congrArg UnitaryOperator same) (1 : UnitaryOperator a) = 1 := by
  cases same
  rfl

/-- A chronological simulation relates the complete updated stores and the selected matrices.
The records retain their own actual paths. -/
def Carries (same : outer.quantumWires = inner.quantumWires)
    (relation : Store outer → Store inner → Prop)
    {left : Program services outer} {right : Program services inner}
    (before : RecordedLookup left) (after : RecordedLookup right) : Prop :=
  ∀ caller store, relation caller store →
    relation (before.record caller).1 (after.record store).1 ∧
    ∀ environment, after.operator environment store =
      cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
        (before.operator environment caller)

variable {same : outer.quantumWires = inner.quantumWires}
  {relation : Store outer → Store inner → Prop}

lemma Carries.seq {a b : Program services outer} {c d : Program services inner}
    {first : RecordedLookup a} {second : RecordedLookup b}
    {third : RecordedLookup c} {fourth : RecordedLookup d}
    (head : Carries same relation first third) (tail : Carries same relation second fourth) :
    Carries same relation (first.seq second) (third.seq fourth) := by
  intro caller store agree
  have lower := head caller store agree
  have upper := tail _ _ lower.1
  refine ⟨upper.1, fun environment => ?_⟩
  dsimp only [RecordedLookup.seq]
  rw [cast_mul (register_eq_of_quantumWires same), upper.2, lower.2]

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = outer.quantumLayout.wires)

private lemma native_matrix (same : outer.quantumWires = inner.quantumWires)
    (environment : OracleModel.empty.Interpretation)
    (native : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :
    (unitaryOfEqualWires _ inner.quantumLayout
      (wires.trans (quantumLayout_wires_of_quantumWires same)) native).matrix environment =
      cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
        ((unitaryOfEqualWires _ outer.quantumLayout wires native).matrix environment) :=
  placedOfWires_eq_cast physical.toQuantum native environment outer.identitiesNodup
    inner.identitiesNodup same wires _ (register_eq_of_quantumWires same)

lemma native_carries (same : outer.quantumWires = inner.quantumWires)
    (relation : Store outer → Store inner → Prop)
    (native : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :
    Carries same relation (FixedUnlookup.nativeLaw (services := services) physical wires native)
      (FixedUnlookup.nativeLaw physical
        (wires.trans (quantumLayout_wires_of_quantumWires same)) native) :=
  fun _ _ agree => ⟨agree, fun env => native_matrix physical wires same env native⟩

variable (frame : SelectorFrame encoding width)

def selectorLaw (leaf : Fin (2 ^ width) → Program services outer)
    (law : ∀ index, RecordedLookup (leaf index)) :
    RecordedLookup (frame.circuit physical wires leaf (SelectorTrie.full width)) where
  record := frame.circuitAtRecord physical wires leaf (fun i => (law i).record)
    (SelectorTrie.full width) 0 (by omega) 0 (by omega)
  operator := fun env => frame.circuitAtOperator physical wires leaf (fun i => (law i).record)
    (fun i => (law i).operator env) env (SelectorTrie.full width) 0 (by omega) 0 (by omega)
  executes := fun environment =>
    frame.circuitAt_execute physical wires leaf (fun i => (law i).record)
      (fun i => (law i).operator environment.quantum) environment
      (fun i => (law i).executes environment) (SelectorTrie.full width) 0 (by omega) 0 (by omega)

open SelectorFrame

private lemma tree_carries {left : Fin (2 ^ width) → Program services outer}
    {right : Fin (2 ^ width) → Program services inner}
    (before : ∀ i, RecordedLookup (left i)) (after : ∀ i, RecordedLookup (right i))
    (leaves : ∀ i, Carries same relation (before i) (after i))
    {remaining : Nat} (tree : SelectorTrie remaining) (depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width)
    (caller : Store outer) (store : Store inner) (agree : relation caller store) :
    let extended := wires.trans (quantumLayout_wires_of_quantumWires same)
    relation (frame.circuitAtRecord physical wires left (fun i => (before i).record)
      tree depth fits offset bounded caller).1
      (frame.circuitAtRecord physical extended right (fun i => (after i).record)
        tree depth fits offset bounded store).1 ∧
    ∀ env, frame.circuitAtOperator physical extended right (fun i => (after i).record)
        (fun i => (after i).operator env) env tree depth fits offset bounded store =
      cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
        (frame.circuitAtOperator physical wires left (fun i => (before i).record)
          (fun i => (before i).operator env) env tree depth fits offset bounded caller) := by
  induction tree generalizing depth offset caller store with
  | skip => exact ⟨agree, fun _ => (cast_one (register_eq_of_quantumWires same)).symm⟩
  | leaf => exact leaves _ _ _ agree
  | @fork remaining lower upper lowerIH upperIH =>
    have first := lowerIH (depth + 1) (by omega) offset (left_bound bounded) caller store agree
    have next := upperIH (depth + 1) (by omega) (offset + 2 ^ remaining)
      (right_bound bounded) _ _ first.1
    refine ⟨next.1, fun env => ?_⟩
    dsimp only [circuitAtOperator]
    rw [next.2, first.2]
    simp only [cast_mul (register_eq_of_quantumWires same), native_matrix physical wires same]

/-- Each branch receives the true previous store. -/
lemma selector_carries {left : Fin (2 ^ width) → Program services outer}
    {right : Fin (2 ^ width) → Program services inner}
    (before : ∀ i, RecordedLookup (left i)) (after : ∀ i, RecordedLookup (right i))
    (leaves : ∀ i, Carries same relation (before i) (after i)) :
    Carries same relation (selectorLaw physical wires frame left before)
      (selectorLaw physical (wires.trans (quantumLayout_wires_of_quantumWires same))
        frame right after) :=
  tree_carries physical wires frame before after leaves (SelectorTrie.full width)
    0 (by omega) 0 (by omega)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
