/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical

/-!
# The actual ordered native instruction word

Every instruction retains its complete model-owned token or granted query,
including parameters, and its ordered physical arguments. A resource
coordinate cannot replace the token. This projection serializes the actual
construction order; it supplies no semantics, cost or new implementation.
-/

namespace QuantumAlg

/-- Complete operation instances and their ordered physical argument lists. -/
public abbrev NativeInstruction (gates : GateModel) (oracles : OracleModel) :=
  (gates.Token × List Nat) ⊕ (oracles.Query × List Nat)

namespace UnitaryLeaf

/-- Read the actual token/query and the same ordered systems used by this leaf. -/
public def nativeInstruction {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} :
    UnitaryLeaf gates oracles layout → NativeInstruction gates oracles
  | .gate application => .inl (application.occurrence.token,
      (.gate application : UnitaryLeaf gates oracles layout).systemIdx)
  | .oracle application => .inr (application.occurrence.query,
      (.oracle application : UnitaryLeaf gates oracles layout).systemIdx)

/-- A native instruction equality retains the complete token and ordered physical arguments. -/
public lemma nativeInstruction_gate_eq_iff {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count}
    (first second : GateModel.Application gates layout) :
    (gate (oracles := oracles) first).nativeInstruction =
        (gate (oracles := oracles) second).nativeInstruction ↔
      first.occurrence.token = second.occurrence.token ∧
        first.occurrence.placement.layout.identities =
          second.occurrence.placement.layout.identities := by
  constructor
  · intro same
    exact Prod.mk.inj (Sum.inl.inj same)
  · intro same
    exact congrArg Sum.inl (Prod.ext same.1 same.2)

/-- A query instruction equality retains the granted query and its ordered physical arguments. -/
public lemma nativeInstruction_oracle_eq_iff {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count}
    (first second : OracleModel.Application oracles layout) :
    (oracle (gates := gates) first).nativeInstruction =
        (oracle (gates := gates) second).nativeInstruction ↔
      first.occurrence.query = second.occurrence.query ∧
        first.occurrence.placement.layout.identities =
          second.occurrence.placement.layout.identities := by
  constructor
  · intro same
    exact Prod.mk.inj (Sum.inr.inj same)
  · intro same
    exact congrArg Sum.inr (Prod.ext same.1 same.2)

end UnitaryLeaf

namespace UnitarySequence

/-- Actual chronological native occurrences, retaining every operation parameter and address. -/
public def nativeWord {gates : GateModel} {oracles : OracleModel} :
    {count : Nat} → {layout : QuantumLayout count} →
    UnitarySequence gates oracles layout → List (NativeInstruction gates oracles)
  | _, _, .id _ => []
  | _, _, .leaf atom => [atom.nativeInstruction]
  | _, _, .seq left right => left.nativeWord ++ right.nativeWord
  | _, _, .embed _ body => body.nativeWord
  | _, _, .parallel left right _ _ _ => left.nativeWord ++ right.nativeWord
  | _, _, .iterate repetitions body => (List.replicate repetitions body.nativeWord).flatten
  | _, _, .indexedProduct _ _ start step =>
      start.nativeWord ++ (List.ofFn fun index => (step index).nativeWord).flatten
  | _, _, .macroCall _ body => body.nativeWord

private lemma identities_relabel_of_fixed {count : Nat} (layout : QuantumLayout count)
    (physical : Nat ↪ Nat)
    (fixed : ∀ index, physical (layout.wire index).identity = (layout.wire index).identity) :
    (layout.relabel physical).identities = layout.identities := by
  simp only [QuantumLayout.identities]
  congr 1
  funext index
  exact fixed index

private lemma nativeInstruction_relabel_of_fixed {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} (atom : UnitaryLeaf gates oracles layout)
    (physical : Nat ↪ Nat)
    (fixed : ∀ index, physical (layout.wire index).identity = (layout.wire index).identity) :
    (atom.relabel physical).nativeInstruction = atom.nativeInstruction := by
  cases atom with
  | gate application =>
      apply congrArg (fun systems => Sum.inl (application.occurrence.token, systems))
      apply identities_relabel_of_fixed
      intro index
      rw [← application.application_wire_identity index, fixed]
  | oracle application =>
      apply congrArg (fun systems => Sum.inr (application.occurrence.query, systems))
      apply identities_relabel_of_fixed
      intro index
      have same := congrArg QuantumWire.identity (application.embedding.wire_eq index)
      rw [← same, fixed]

/-- Relocation that fixes all existing source wires fixes the complete native word. -/
lemma nativeWord_relabel_of_fixed {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} (body : UnitarySequence gates oracles layout)
    (physical : Nat ↪ Nat)
    (fixed : ∀ index, physical (layout.wire index).identity = (layout.wire index).identity) :
    (body.relabel physical).nativeWord = body.nativeWord := by
  revert fixed
  induction body with
  | id => intro fixed; rfl
  | leaf atom =>
      intro fixed
      exact congrArg List.singleton (nativeInstruction_relabel_of_fixed atom physical fixed)
  | seq left right leftIH rightIH =>
      intro fixed
      simp only [relabel, nativeWord, leftIH fixed, rightIH fixed]
  | embed placement body bodyIH =>
      intro fixed
      apply bodyIH
      intro index
      rw [← placement.wire_eq index]
      exact fixed (placement.position index)
  | parallel left right leftPlacement rightPlacement disjoint leftIH rightIH =>
      intro fixed
      have first := leftIH (fun index => by
        rw [← leftPlacement.wire_eq index]
        exact fixed (leftPlacement.position index))
      have second := rightIH (fun index => by
        rw [← rightPlacement.wire_eq index]
        exact fixed (rightPlacement.position index))
      simp only [relabel, nativeWord, first, second]
  | iterate repetitions body bodyIH =>
      intro fixed
      simp only [relabel, nativeWord, bodyIH fixed]
  | indexedProduct label steps start step startIH stepIH =>
      intro fixed
      simp only [relabel, nativeWord, startIH fixed, funext (fun index => stepIH index fixed)]
  | macroCall name body bodyIH =>
      intro fixed
      exact bodyIH fixed

end UnitarySequence

namespace UnitaryCircuit

/-- The exact chronological native word is read from this circuit's actual construction. -/
public def nativeWord {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} (body : UnitaryCircuit gates oracles layout) :
    List (NativeInstruction gates oracles) := body.sequence.nativeWord

end UnitaryCircuit

end QuantumAlg
