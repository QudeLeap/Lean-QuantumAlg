/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Arithmetic
import all QuantumAlg.Util.Nat.FixedWidth.Unit.Word.Multiplication

/-! # Canonical runtime-unit arithmetic in the actual stage

The constructor consumes actual caller references; arithmetic interpretations do not select code.
The original physical bank and chronological records remain present [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime
open NormalizedVector ClassicalRoutines.Modular
attribute [local instance] Classical.decEq
open scoped BigOperators
variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

def stageImageVector (ctx : RuntimeCtx .quantum) (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (index : Nat) (initial : Fin 2) (input : Fin (2 ^ width))
    (reference : Reference.Index) (power feedback : Complex) (outcome : Fin 2) :
    HilbertVector (ctx.register.prod Reference) :=
  ∑ bit : Fin 2,
    ((Gate.HOp bit initial * power) *
      ((if bit = 0 then 1 else feedback) * (invSqrt2 * character outcome (finTwoEquiv bit)))) •
    EncodedPower.wordKet ctx width sameWires Reference 0
      ((EncodedPower.imageWord width N positive fitted unit index
        (finTwoEquiv bit) (BitVec.ofFin input)).toFin) reference

lemma reference_apply_congr {Local : Register} {left right : HilbertOperator Local}
    (equal : left = right) (Reference : Register) (vector : HilbertVector (Local.prod Reference)) :
    HilbertOperator.applyVec (R := Local.prod Reference)
      (referenceLift (Local := Local) Reference left) vector =
    HilbertOperator.applyVec (R := Local.prod Reference)
      (referenceLift (Local := Local) Reference right) vector := by
  exact congrArg (fun operator : HilbertOperator Local =>
    HilbertOperator.applyVec (R := Local.prod Reference)
      (referenceLift (Local := Local) Reference operator) vector) equal

/-- A zero genuine middle Kraus operator makes the complete physical sandwich zero. -/
private lemma sandwich_zero {R : Register} (left middle right : HilbertOperator R)
    (zero : middle = 0) : left * middle * right = 0 := by
  rw [zero, mul_zero, zero_mul]

/-- Read the genuine physical MZ outcome tag as a finite bit without changing its record. -/
def measuredOutcome (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment)
    (outcome : (actual caller noQuantum m ell width inverse outputs base modulus position
      environment).1) : Fin 2 :=
  placedOutcome (Physical.layout width).control (Physical.qubits width)
    (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
    outcome.2.2

/-- Modulus, unit and exponent remain in an independent finite source-image data scope. -/
def sourceImages (width N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (index : Nat) (input : Fin (2 ^ width)) :
    Fin 2 → Fin (2 ^ width) :=
  fun bit => (EncodedPower.imageIndex width N positive fitted unit index bit input).2

/-- The physical head and tail combine a unit-word image on the same register. -/
private lemma physical_word_image (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment)
    (store : Store (StageCtx caller noQuantum m ell width))
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension)
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ)
    (index : Nat) (scalar : Complex)
    {middle : HilbertOperator (StageCtx caller noQuantum m ell width).register}
    (acted : ∀ (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ width))
      (reference : Reference.Index), input.val < N →
      HilbertOperator.applyVec
        (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
        (referenceLift Reference middle)
        (EncodedPower.wordKet (StageCtx caller noQuantum m ell width) width
          (context_wires caller noQuantum m ell width) Reference bit input reference) =
      scalar • EncodedPower.imageKet (StageCtx caller noQuantum m ell width) width
        (context_wires caller noQuantum m ell width) Reference N positive fitted unit
          index bit input reference) :
    ∀ (Reference : Register) (initial : Fin 2) (input : Fin (2 ^ width))
      (reference : Reference.Index), input.val < N →
      HilbertOperator.applyVec
        (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
        (referenceLift Reference
          (tailOperator caller noQuantum m ell width inverse outputs position environment
            store outcome * middle *
              ((single caller noQuantum m ell width Gate.HOp).matrix environment.quantum :
                HilbertOperator (StageCtx caller noQuantum m ell width).register)))
        (EncodedPower.wordKet (StageCtx caller noQuantum m ell width) width
          (context_wires caller noQuantum m ell width) Reference initial input reference) =
      stageImageVector (StageCtx caller noQuantum m ell width) width
        (context_wires caller noQuantum m ell width) Reference N positive fitted unit index
        initial input reference scalar
        (feedbackScalar caller noQuantum m ell width inverse outputs position position.val le_rfl
          store)
        (placedOutcome (Physical.layout width).control (Physical.qubits width)
          (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
            outcome) := by
  intro Reference initial input reference canonical
  exact stage_chain caller noQuantum m ell width inverse outputs position environment store
    outcome middle scalar Reference initial input reference
    (sourceImages width N positive fitted unit index input)
    (fun bit => acted Reference bit input reference canonical)

/-- Complete output data uses a named modulus and the genuine finite measurement tag. -/
def actualWordImage (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell (width + 1)) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment)
    (original : Store (StageCtx caller noQuantum m ell (width + 1)) × model.HiddenState)
    (N : Nat) (positive : 0 < N)
    (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ)
    (Reference : Register) (initial : Fin 2) (input : Fin (2 ^ (width + 1)))
    (reference : Reference.Index)
    (outcome : (actual caller noQuantum m ell (width + 1) inverse outputs base modulus position
      environment).1) : HilbertVector ((StageCtx caller noQuantum m ell (width + 1)).register.prod
        Reference) :=
  stageImageVector (StageCtx caller noQuantum m ell (width + 1)) (width + 1)
        (context_wires caller noQuantum m ell (width + 1)) Reference
        N positive fitted unit position.rev.val initial input
          reference
        (EncodedPower.powerScalar (StageCtx caller noQuantum m ell (width + 1)) width base modulus
          position.rev.val environment original)
        (feedbackScalar caller noQuantum m ell (width + 1) inverse outputs position
          position.val le_rfl original.1)
        (measuredOutcome caller noQuantum m ell (width + 1) inverse outputs base modulus
          position environment outcome)

/-- The actual Stage action instantiates the true modulus read internally. -/
lemma stage_word_image (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell (width + 1)) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment)
    (original : Store (StageCtx caller noQuantum m ell (width + 1)) × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val) :
    let chosen := actual caller noQuantum m ell (width + 1) inverse outputs base modulus
      position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (initial : Fin 2) (input : Fin (2 ^ (width + 1)))
        (reference : Reference.Index), input.val < (original.1.read modulus).toNat →
      HilbertOperator.applyVec (R := (StageCtx caller noQuantum m ell (width + 1)).register.prod
        Reference)
        (referenceLift (Local := (StageCtx caller noQuantum m ell (width + 1)).register)
          Reference (chosen.2.2.operator original outcome))
        (EncodedPower.wordKet (StageCtx caller noQuantum m ell (width + 1)) (width + 1)
          (context_wires caller noQuantum m ell (width + 1)) Reference initial input reference) =
      actualWordImage caller noQuantum m ell width inverse outputs base modulus position
        environment original (original.1.read modulus).toNat positive fitted unit
          Reference initial input reference outcome := by
  dsimp only
  intro outcome
  have factor := positive_operator caller noQuantum m ell width inverse outputs base modulus
    position environment original outcome
  have action := EncodedPower.power_word_ket (StageCtx caller noQuantum m ell (width + 1))
    width (context_wires caller noQuantum m ell (width + 1)) base modulus position.rev.val
    environment original positive fitted unit baseValue outcome.2.1
  rcases action with zero | action
  · left
    exact factor.trans (sandwich_zero
      (R := (StageCtx caller noQuantum m ell (width + 1)).register) _ _ _ zero)
  · right
    have chain := physical_word_image caller noQuantum m ell (width + 1) inverse outputs
      position environment original.1 outcome.2.2 (original.1.read modulus).toNat
      positive fitted unit position.rev.val
      (EncodedPower.powerScalar (StageCtx caller noQuantum m ell (width + 1)) width base modulus
        position.rev.val environment original) action
    intro Reference initial input reference canonical
    exact (reference_apply_congr factor Reference
      (EncodedPower.wordKet (StageCtx caller noQuantum m ell (width + 1)) (width + 1)
        (context_wires caller noQuantum m ell (width + 1)) Reference initial input reference)).trans
      (chain Reference initial input reference canonical)


end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
