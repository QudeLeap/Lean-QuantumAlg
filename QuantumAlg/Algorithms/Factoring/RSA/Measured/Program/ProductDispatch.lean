/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Algorithms.Factoring.RSA.Configuration
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Selected.WordTree
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # The original first measured RSA member with literal stored-arm dispatch -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model resultBits)
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable [configuration : Configuration]

private abbrev frame (base : RuntimeCtx .quantum) (N : Nat) :=
  Recycling.ClassicalFrame.context base N 1

private abbrev frameNoQuantum (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N : Nat) :=
  Recycling.ClassicalFrame.frameNoQuantum base noQuantum N 1

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

abbrev bank : RuntimeCtx .quantum :=
  context (frame base N) (frameNoQuantum base noQuantum N)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

private abbrev transport :=
  parentTransport (frame base N) (frameNoQuantum base noQuantum N)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

/-- Read the original batch-zero parameter from its actual storage below the bank. -/
def storedParameter :
    CInputRef (bank base noQuantum N) (Circuit.ProductTag.Parameter (modulusBits N)) := by
  let original : CInputRef (bank base noQuantum N) (ParameterShape N) :=
    ClassicalRoutines.FirstAccepted.cellRead ((transport base noQuantum N).liftWrite
      (Recycling.ClassicalFrame.parameterRef base N 1 0))
  exact original

/-- Use the original member-zero packed destination on the same bank. -/
def packedDestination :
    CWriteRef (bank base noQuantum N) (.bits (resultBits (shortLogBits N) (tradeoffBits N))) :=
  (transport base noQuantum N).liftWrite
    (Recycling.ClassicalFrame.packedRef base N 1 0 ⟨0, Nat.zero_lt_succ _⟩)

private def withFirst (word : Fin (2 ^ modulusBits N)) : (ParameterShape N).Value :=
  .product (.unsignedWord word) (.product (.bit false)
    (.unsignedWord ⟨0, pow_pos (by decide) _⟩))

omit configuration in
private lemma original_coefficients (raw : (ParameterShape N).Value) :
    let picked := withFirst N (Circuit.ProductTag.wordIndex raw.first)
    parameterGenerator N picked = parameterGenerator N raw ∧
      parameterTargetWord N picked = parameterTargetWord N raw := by
  cases raw with
  | product word _ =>
    cases word
    exact ⟨rfl, rfl⟩

private def foldMeasured (input : Input N)
    (generator target : (ZMod (modulusWord N).toNat)ˣ) :
    Circuit model (bank base noQuantum N) (bank base noQuantum N) :=
  .embed (ContextEmbedding.identity (bank base noQuantum N))
    (ShortDLP.CompiledMAU.Recycling.Measured.member
      (frame base N) (frameNoQuantum base noQuantum N)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (measuredRSA_arithmeticBits_atLeastTwo input) (modulusWord N) generator target)

def arm (input : Input N) (word : Fin (2 ^ modulusBits N)) :
    Circuit model (bank base noQuantum N) (bank base noQuantum N) :=
  foldMeasured base noQuantum N input (parameterGenerator N (withFirst N word))
    (parameterTargetWord N (withFirst N word))

/-- Every raw input still selects the identical fixed measured member, including fallback values. -/
lemma arm_eq_original (input : Input N) (raw : (ParameterShape N).Value) :
    arm base noQuantum N input (Circuit.ProductTag.wordIndex raw.first) =
      foldMeasured base noQuantum N input (parameterGenerator N raw) (parameterTargetWord N raw) :=
  congrArg₂ (foldMeasured base noQuantum N input) (original_coefficients N raw).1
    (original_coefficients N raw).2

/-- Store each original measured arm in the actual retained parameter's finite dispatch. -/
def selected (input : Input N) :
    Circuit model (bank base noQuantum N) (bank base noQuantum N) :=
  Circuit.ProductFieldCases.code (width := modulusBits N) (storedParameter base noQuantum N)
    (arm base noQuantum N input)

/-- Each selector path records the complete raw parameter and the actual measured child path. -/
def selectedPaths (input : Input N) :
    (selected base noQuantum N input).Path ≃
      (Σ raw : (Circuit.ProductTag.Parameter (modulusBits N)).Value,
        (arm base noQuantum N input (Circuit.ProductTag.wordIndex raw.first)).Path) := by
  let parameter := storedParameter base noQuantum N
  let arms := arm base noQuantum N input
  change (Circuit.ProductFieldCases.code parameter arms).Path ≃
    (Σ raw : (Circuit.ProductTag.Parameter (modulusBits N)).Value,
      (arms (Circuit.ProductTag.wordIndex raw.first)).Path)
  exact Circuit.ProductFieldCases.paths parameter arms

lemma selected_size (input : Input N) :
    (selected base noQuantum N input).size =
      2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) +
        Circuit.WordTree.armSize (modulusBits N) (fun label =>
          arm base noQuantum N input
            (Circuit.ProductFieldCases.wordEquiv (modulusBits N) label)) := by
  let parameter := storedParameter base noQuantum N
  let arms := arm base noQuantum N input
  change (Circuit.ProductFieldCases.code parameter arms).size =
    2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) +
      Circuit.WordTree.armSize (modulusBits N) (Circuit.ProductFieldCases.fromLabels arms)
  exact Circuit.ProductFieldCases.code_size parameter arms

private def pack :
    Circuit model (bank base noQuantum N) (bank base noQuantum N) :=
  Packing.code (frame base N) (frameNoQuantum base noQuantum N)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (packedDestination base noQuantum N)

private def reset :
    Circuit model (bank base noQuantum N) (bank base noQuantum N) :=
  Reload.resetReload (frame base N) (frameNoQuantum base noQuantum N)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat

/-- Execute the original member, paid packing and complete same-bank reset in source order. -/
def code (input : Input N) :
    Circuit model (bank base noQuantum N) (bank base noQuantum N) :=
  ((selected base noQuantum N input).seq (pack base noQuantum N)).seq (reset base noQuantum N)

/-- The first round includes the full stored dispatch size and both original suffix sizes. -/
lemma code_size (input : Input N) :
    (code base noQuantum N input).size =
      1 + (1 + (selected base noQuantum N input).size + (pack base noQuantum N).size) +
        (reset base noQuantum N).size := rfl

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch
