/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Gate.Placement.Construction
public import QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Base.Gate.Placement.Construction
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-!
# Actual word operands of a fixed declared native family

The declaration's token type is literally an existing left family plus three
modes and two bounded words. Selection performs only a fixed right injection
and type transport. Neither an operator nor a label-conversion callback can be
supplied. The actual input references, mode and qubit position are fixed before
execution. This descriptor adds no execution instruction or operand arithmetic.
-/

namespace QuantumAlg.GateModel

/-- Two existing stored words for a declaration-owned three-mode one-qubit family. -/
public structure Operands (model : GateModel) (ctx : RuntimeCtx .quantum)
    (leftToken : Type) (numeratorWidth denominatorWidth : Nat) where
  /-- The declared token has this literal sum representation, without a codec. -/
  tokenType : model.Token =
    (leftToken ⊕ (Fin 3 × (Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth))))
  /-- Every member of the right family acts on exactly one qubit. -/
  signature : ∀ mode words,
    model.signature (cast tokenType.symm (Sum.inr (mode, words))) = QuantumSignature.qubits 1
  /-- The actual existing numerator cell. -/
  numerator : CInputRef ctx (.unsignedWord numeratorWidth)
  /-- The actual existing denominator cell. -/
  denominator : CInputRef ctx (.unsignedWord denominatorWidth)
  /-- One fixed mode of the already declared family. -/
  mode : Fin 3
  /-- One fixed actual physical system. -/
  target : Fin ctx.systemCount
  /-- The selected physical system has the declaration's qubit dimension. -/
  qubit : (ctx.quantumLayout.wire target).dimension = 2

namespace Operands

variable {model : GateModel} {ctx : RuntimeCtx .quantum} {leftToken : Type}
    {numeratorWidth denominatorWidth : Nat}

/-- Select the literal right token represented by the actual pair, without any computation. -/
public def label (operands : Operands model ctx leftToken numeratorWidth denominatorWidth)
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) : model.Token :=
  cast operands.tokenType.symm (Sum.inr (operands.mode, words))

/-- Returning the selected token to its declared sum type retains the exact mode and pair. -/
public lemma gateOperands_label_encoding
    (operands : Operands model ctx leftToken numeratorWidth denominatorWidth)
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    cast operands.tokenType (operands.label words) = Sum.inr (operands.mode, words) := by
  simp only [label, cast_cast, cast_eq]

private def atSignature (token : model.Token) {signature : QuantumSignature}
    (same : model.signature token = signature)
    (position : Fin signature.systemCount ↪ Fin ctx.systemCount)
    (dimensions : ∀ index,
      (ctx.quantumLayout.wire (position index)).dimension = signature.dimension index) :
    Application model ctx.quantumLayout := by
  cases same
  exact Application.ofPositions model token ctx.quantumLayout position dimensions

private lemma atSignature_token (token : model.Token) {signature : QuantumSignature}
    (same : model.signature token = signature)
    (position : Fin signature.systemCount ↪ Fin ctx.systemCount)
    (dimensions : ∀ index,
      (ctx.quantumLayout.wire (position index)).dimension = signature.dimension index) :
    (atSignature token same position dimensions).occurrence.token = token := by
  cases same
  rfl

/-- Place the selected original token on the descriptor's fixed actual qubit. -/
public def application (operands : Operands model ctx leftToken numeratorWidth denominatorWidth)
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    Application model ctx.quantumLayout :=
  atSignature (operands.label words) (operands.signature operands.mode words)
    ⟨fun _ => operands.target, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
    (fun _ => operands.qubit)

/-- The actual placed application retains that same declared token. -/
public lemma gateOperands_application_token
    (operands : Operands model ctx leftToken numeratorWidth denominatorWidth)
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    (operands.application words).occurrence.token = operands.label words :=
  atSignature_token _ _ _ _

/-- The event coordinate is owned by the exact token used for the placed operator. -/
public lemma gateOperands_application_coordinate
    (operands : Operands model ctx leftToken numeratorWidth denominatorWidth)
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    (operands.application words).coordinate = model.coordinate (operands.label words) := by
  rw [Application.application_coordinate_from_token, gateOperands_application_token]

end Operands

end QuantumAlg.GateModel
