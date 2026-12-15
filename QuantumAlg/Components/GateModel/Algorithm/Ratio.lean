/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Gates.Rotation.Operator
public import QuantumAlg.Core.Base.Gate.Placement
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Components.Gates.Rotation.Operator
import all QuantumAlg.Core.Base.Gate.Placement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Fixed ratio parameters within the original algorithm gate grant

The left tokens retain every original algorithm gate. Right tokens name only
three fixed rotations from two bounded natural-number operands: the literal
ratio angle, its half, and its negative half. Every token has exactly an old
operator, signature and accounting coordinate. This declaration provides no
operand computation, dynamic execution instruction or classical transcendental
algorithm. Its exact rotations use the original arbitrary one-qubit model.
-/

namespace QuantumAlg.AlgorithmGate.Ratio

noncomputable section

/-- Two bounded mathematical operand labels; no packed physical cell is introduced. -/
public abbrev Words (numeratorWidth denominatorWidth : Nat) :=
  Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)

/-- Original tokens plus a closed three-mode family of finite ratio operands. -/
public abbrev Token (numeratorWidth denominatorWidth : Nat) :=
  AlgorithmGate.Token ⊕ (Fin 3 × Words numeratorWidth denominatorWidth)

/-- Exact ratio parameter of a native rotation, not a classical arithmetic implementation. -/
public def angle (numerator denominator : Nat) : Real :=
  -2 * Real.arccos (Real.sqrt ((numerator : Real) / (denominator : Real)))

/-- Modes zero, one and two are respectively full, half and negative half. -/
public def modeAngle (mode : Fin 3) (parameter : Real) : Real :=
  if mode.val = 0 then parameter else if mode.val = 1 then parameter / 2 else -(parameter / 2)

/-- The declaration-owned correspondence selects only original native tokens. -/
@[expose] public def oldToken {numeratorWidth denominatorWidth : Nat} :
    Token numeratorWidth denominatorWidth → AlgorithmGate.Token
  | .inl token => token
  | .inr (mode, numerator, denominator) =>
      .singleQubit (rotYOp (modeAngle mode (angle numerator.val denominator.val)))

/-- A finite operand representation of a subset of the original gate family. -/
@[expose, implicit_reducible]
public def model (numeratorWidth denominatorWidth : Nat) : GateModel where
  Token := Token numeratorWidth denominatorWidth
  Coordinate := AlgorithmGate.Coordinate
  coordinateDecidableEq := inferInstance
  signature token := AlgorithmGate.model.signature (oldToken token)
  operator token := AlgorithmGate.model.operator (oldToken token)
  coordinate token := AlgorithmGate.model.coordinate (oldToken token)

/-- Every original gate is retained without changing its token. -/
public lemma ratio_oldToken_left {numeratorWidth denominatorWidth : Nat}
    (token : AlgorithmGate.Token) :
    oldToken (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      (.inl token) = token := rfl

/-- Every token has exactly its original physical signature. -/
public lemma ratio_signature {numeratorWidth denominatorWidth : Nat}
    (token : Token numeratorWidth denominatorWidth) :
    (model numeratorWidth denominatorWidth).signature token =
      AlgorithmGate.model.signature (oldToken token) := rfl

/-- Every token retains its exact original operator. -/
public lemma ratio_operator {numeratorWidth denominatorWidth : Nat}
    (token : Token numeratorWidth denominatorWidth) :
    (model numeratorWidth denominatorWidth).operator token =
      AlgorithmGate.model.operator (oldToken token) := rfl

/-- Re-encoding retains the original accounting coordinate. -/
public lemma ratio_coordinate {numeratorWidth denominatorWidth : Nat}
    (token : Token numeratorWidth denominatorWidth) :
    (model numeratorWidth denominatorWidth).coordinate token =
      AlgorithmGate.model.coordinate (oldToken token) := rfl

/-- All finite ratio modes act on exactly one qubit. -/
public lemma ratio_right_signature {numeratorWidth denominatorWidth : Nat}
    (mode : Fin 3) (words : Words numeratorWidth denominatorWidth) :
    (model numeratorWidth denominatorWidth).signature (.inr (mode, words)) =
      QuantumSignature.qubits 1 := rfl

/-- Every ratio token emits the original single-qubit coordinate. -/
public lemma ratio_right_coordinate {numeratorWidth denominatorWidth : Nat}
    (mode : Fin 3) (words : Words numeratorWidth denominatorWidth) :
    (model numeratorWidth denominatorWidth).coordinate (.inr (mode, words)) =
      .singleQubit := rfl

/-- Re-encode the same physical placement using its original gate token. -/
@[expose] public def oldApplication {numeratorWidth denominatorWidth count : Nat}
    {layout : QuantumLayout count}
    (application : GateModel.Application (model numeratorWidth denominatorWidth) layout) :
    GateModel.Application AlgorithmGate.model layout where
  occurrence :=
    { token := oldToken application.occurrence.token
      placement := application.occurrence.placement }
  embedding := application.embedding

/-- The complete placed operator is unchanged, including its untouched complement. -/
public lemma ratio_oldApplication_operator {numeratorWidth denominatorWidth count : Nat}
    {layout : QuantumLayout count}
    (application : GateModel.Application (model numeratorWidth denominatorWidth) layout) :
    (oldApplication application).operator = application.operator := rfl

/-- The same actual placed occurrence emits the original coordinate. -/
public lemma ratio_oldApplication_coordinate {numeratorWidth denominatorWidth count : Nat}
    {layout : QuantumLayout count}
    (application : GateModel.Application (model numeratorWidth denominatorWidth) layout) :
    (oldApplication application).coordinate = application.coordinate := rfl

end

end QuantumAlg.AlgorithmGate.Ratio
