/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.NativeWord
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical

/-!
# Complete ordered native words under actual physical relocation

Physical relocation retains the complete model-owned operation token/query
and maps every ordered physical argument individually. The resulting word
retains the original instruction order, including the full iteration tree.
-/

namespace QuantumAlg

namespace NativeInstruction

/-- Relocate the ordered physical arguments and retain the complete operation instance. -/
public def relabel {gates : GateModel} {oracles : OracleModel} (physical : Nat → Nat) :
    NativeInstruction gates oracles → NativeInstruction gates oracles
  | .inl (token, systems) => .inl (token, systems.map physical)
  | .inr (query, systems) => .inr (query, systems.map physical)

end NativeInstruction

namespace UnitarySequence

private lemma identities_relabel {count : Nat} (layout : QuantumLayout count)
    (physical : Nat ↪ Nat) :
    (layout.relabel physical).identities = layout.identities.map physical := by
  simp only [QuantumLayout.identities, List.map_ofFn]
  rfl

private lemma nativeInstruction_relabel {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} (atom : UnitaryLeaf gates oracles layout)
    (physical : Nat ↪ Nat) :
    (atom.relabel physical).nativeInstruction =
      NativeInstruction.relabel physical atom.nativeInstruction := by
  cases atom with
  | gate application =>
    exact congrArg (fun systems => Sum.inl (application.occurrence.token, systems))
      (identities_relabel application.occurrence.placement.layout physical)
  | oracle application =>
    exact congrArg (fun systems => Sum.inr (application.occurrence.query, systems))
      (identities_relabel application.occurrence.placement.layout physical)

/-- Actual relocation maps every ordered physical argument without changing operations or
chronology. -/
lemma nativeWord_relabel {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} (body : UnitarySequence gates oracles layout)
    (physical : Nat ↪ Nat) :
    (body.relabel physical).nativeWord =
      body.nativeWord.map (NativeInstruction.relabel physical) := by
  induction body with
  | id => rfl
  | leaf atom =>
    exact congrArg List.singleton (nativeInstruction_relabel atom physical)
  | seq left right leftIH rightIH => simp [relabel, nativeWord, leftIH, rightIH]
  | embed placement body bodyIH => exact bodyIH
  | parallel left right leftPlacement rightPlacement disjoint leftIH rightIH =>
    simp [relabel, nativeWord, leftIH, rightIH]
  | iterate repetitions body bodyIH => simp [relabel, nativeWord, bodyIH]
  | indexedProduct label steps start step startIH stepIH =>
    simp [relabel, nativeWord, startIH, funext stepIH]
    rfl
  | macroCall name body bodyIH => exact bodyIH

end UnitarySequence

namespace UnitaryCircuit

/-- Relocate every ordered native physical argument and retain all tokens and instruction order. -/
public lemma nativeWord_relabel {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count} (body : UnitaryCircuit gates oracles layout)
    (physical : Nat ↪ Nat) :
    (body.relabel physical).nativeWord =
      body.nativeWord.map (NativeInstruction.relabel physical) :=
  UnitarySequence.nativeWord_relabel body.sequence physical

end UnitaryCircuit

end QuantumAlg
