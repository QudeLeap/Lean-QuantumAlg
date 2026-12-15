/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.GateModel.Algorithm.Ratio
public import QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Sequence
import all QuantumAlg.Components.GateModel.Algorithm.Ratio

/-! # Literal native words in the integer-rotation model

The original word retains its native token, placement and dependency tree.
Only the token's tag changes. Original oracle grants remain unchanged.
-/

namespace QuantumAlg.AlgorithmGate.Ratio

noncomputable section

variable {numeratorWidth denominatorWidth count : Nat} {layout : QuantumLayout count}
    {oracles : OracleModel}

/-- Move an original gate to the left token on the same physical arguments. -/
public def includeApplication
    (application : GateModel.Application AlgorithmGate.model layout) :
    GateModel.Application (model numeratorWidth denominatorWidth) layout where
  occurrence :=
    { token := .inl application.occurrence.token
      placement := application.occurrence.placement }
  embedding := application.embedding

@[simp] lemma oldApplication_includeApplication
    (application : GateModel.Application AlgorithmGate.model layout) :
    oldApplication (includeApplication (numeratorWidth := numeratorWidth)
      (denominatorWidth := denominatorWidth) application) = application := by
  cases application
  rfl

@[simp] lemma includeApplication_operator
    (application : GateModel.Application AlgorithmGate.model layout) :
    (includeApplication (numeratorWidth := numeratorWidth)
      (denominatorWidth := denominatorWidth) application).operator = application.operator := rfl

private def includeSequence : {wires : Nat} → {source : QuantumLayout wires} →
    UnitarySequence AlgorithmGate.model oracles source →
    UnitarySequence (model numeratorWidth denominatorWidth) oracles source
  | _, _, .id layout => .id layout
  | _, _, .leaf (.gate application) => .leaf (.gate (includeApplication application))
  | _, _, .leaf (.oracle application) => .leaf (.oracle application)
  | _, _, .seq first second => .seq (includeSequence first) (includeSequence second)
  | _, _, .embed placement body => .embed placement (includeSequence body)
  | _, _, .parallel first second firstPos secondPos separate =>
      .parallel (includeSequence first) (includeSequence second) firstPos secondPos separate
  | _, _, .iterate count body => .iterate count (includeSequence body)
  | _, _, .indexedProduct name count first step =>
      .indexedProduct name count (includeSequence first) (fun index => includeSequence (step index))
  | _, _, .macroCall name body => .macroCall name (includeSequence body)

/-- Place the original word in the rotation model with the same tree. -/
public def includeWord (word : UnitaryCircuit AlgorithmGate.model oracles layout) :
    UnitaryCircuit (model numeratorWidth denominatorWidth) oracles layout :=
  ⟨includeSequence word.sequence⟩

private lemma includeSequence_matrix (word : UnitarySequence AlgorithmGate.model oracles layout)
    (environment : oracles.Interpretation) :
    (includeSequence (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).toUnitary environment = word.toUnitary environment := by
  induction word with
  | id => rfl
  | leaf atom => cases atom <;> rfl
  | seq first second firstEq secondEq =>
      simp only [includeSequence, UnitarySequence.toUnitary, firstEq, secondEq]
  | embed placement body bodyEq =>
      simp only [includeSequence, UnitarySequence.toUnitary, bodyEq]
  | parallel first second firstPos secondPos separate firstEq secondEq =>
      simp only [includeSequence, UnitarySequence.toUnitary, firstEq, secondEq]
  | iterate count body bodyEq =>
      simp only [includeSequence, UnitarySequence.toUnitary, bodyEq]
  | indexedProduct name count first step firstEq stepEq =>
      simp only [includeSequence, UnitarySequence.toUnitary, firstEq, stepEq]
  | macroCall name body bodyEq =>
      simp only [includeSequence, UnitarySequence.toUnitary, bodyEq]

/-- Every original placed word, including the funded query, acts by the same matrix. -/
public lemma includeWord_matrix (word : UnitaryCircuit AlgorithmGate.model oracles layout)
    (environment : oracles.Interpretation) :
    (includeWord (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).matrix environment = word.matrix environment :=
  includeSequence_matrix word.sequence environment

end

end QuantumAlg.AlgorithmGate.Ratio
