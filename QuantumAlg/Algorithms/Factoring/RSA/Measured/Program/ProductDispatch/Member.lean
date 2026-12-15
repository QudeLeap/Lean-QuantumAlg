/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Algorithms.Factoring.RSA.Configuration
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # Literal dispatch at each original RSA measured member position -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model)
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N count : Nat)

private abbrev frame := Recycling.ClassicalFrame.context base N count

private abbrev frameNoQuantum := Recycling.ClassicalFrame.frameNoQuantum base noQuantum N count

abbrev bank : RuntimeCtx .quantum :=
  context (frame base N count) (frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

private abbrev transport :=
  parentTransport (frame base N count) (frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

def storedParameter (batch : Fin count) :
    CInputRef (bank base noQuantum N count) (Circuit.ProductTag.Parameter (modulusBits N)) := by
  let original : CInputRef (bank base noQuantum N count) (ParameterShape N) :=
    ClassicalRoutines.FirstAccepted.cellRead ((transport base noQuantum N count).liftWrite
      (Recycling.ClassicalFrame.parameterRef base N count batch))
  exact original

private def foldMeasured (input : Input N)
    (generator target : (ZMod (modulusWord N).toNat)ˣ) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  .embed (ContextEmbedding.identity (bank base noQuantum N count))
    (ShortDLP.CompiledMAU.Recycling.Measured.member
      (frame base N count) (frameNoQuantum base noQuantum N count)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (measuredRSA_arithmeticBits_atLeastTwo input) (modulusWord N) generator target)

def arm (input : Input N) (word : Fin (2 ^ modulusBits N)) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  foldMeasured base noQuantum N count input
    (parameterGenerator N (ProductDispatch.withFirst N word))
    (parameterTargetWord N (ProductDispatch.withFirst N word))

/-- Every actual member uses the same original measured arm at every complete raw input. -/
lemma arm_eq_original (input : Input N) (raw : (ParameterShape N).Value) :
    arm base noQuantum N count input (Circuit.ProductTag.wordIndex raw.first) =
      foldMeasured base noQuantum N count input
        (parameterGenerator N raw) (parameterTargetWord N raw) :=
  congrArg₂ (foldMeasured base noQuantum N count input)
    (ProductDispatch.original_coefficients N raw).1 (ProductDispatch.original_coefficients N raw).2

def selected (input : Input N) (batch : Fin count) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  Circuit.ProductFieldCases.code (width := modulusBits N)
    (storedParameter base noQuantum N count batch) (arm base noQuantum N count input)

/-- Recover the original complete selector value and exact dependent measured path. -/
def selectedPaths (input : Input N) (batch : Fin count) :
    (selected base noQuantum N count input batch).Path ≃
      (Σ raw : (Circuit.ProductTag.Parameter (modulusBits N)).Value,
        (arm base noQuantum N count input (Circuit.ProductTag.wordIndex raw.first)).Path) := by
  let parameter := storedParameter base noQuantum N count batch
  let arms := arm base noQuantum N count input
  change (Circuit.ProductFieldCases.code parameter arms).Path ≃
    (Σ raw : (Circuit.ProductTag.Parameter (modulusBits N)).Value,
      (arms (Circuit.ProductTag.wordIndex raw.first)).Path)
  exact Circuit.ProductFieldCases.paths parameter arms

private def pack (batch : Fin count) (index : Fin membersPerBatch) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  Packing.code (frame base N count) (frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    ((transport base noQuantum N count).liftWrite
      (Recycling.ClassicalFrame.packedRef base N count batch index))

private def reset :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  Reload.resetReload (frame base N count) (frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat

/-- Replace only the selector of the original chronological member at the actual bank references. -/
def code (input : Input N) (batch : Fin count) (index : Fin membersPerBatch) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  ((selected base noQuantum N count input batch).seq (pack base noQuantum N count batch index)).seq
    (reset base noQuantum N count)

/-- Execute all configured members in the original order on the same physical bank. -/
def members (input : Input N) (batch : Fin count) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  Circuit.forRange membersPerBatch (code base noQuantum N count input batch)

/-- The generic member pipeline specializes to the physically checked original head member. -/
lemma head_eq (input : Input N) :
    code base noQuantum N 1 input 0 ⟨0, Nat.zero_lt_succ _⟩ =
      ProductDispatch.code base noQuantum N input := rfl

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
