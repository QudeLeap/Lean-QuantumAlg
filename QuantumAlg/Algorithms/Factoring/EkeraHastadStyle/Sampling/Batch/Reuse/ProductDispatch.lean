/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Frame
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Selected.WordTree
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed

/-! # Literal stored-arm dispatch in the original first reused Ekerå–Håstad round -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch

open Execution ShortDLP.CompiledMAU

noncomputable section

variable (base : RuntimeCtx .quantum) (N : Nat)

private abbrev sampled := ShorStyle.Canonical.Sampler.Retained.context base N

private abbrev packedShape :=
  CShape.bits (RuntimeRound.resultBits (shortLogBits N) (tradeoffBits N) (arithmeticBits N))

abbrev next : RuntimeCtx .quantum :=
  RuntimeResults.next (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (sampled base N)

private lemma nextWires
    (sameWires : base.quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires) :
    (next base N).quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires :=
  (RuntimeResults.shortDLP_runtimeResult_next_wires
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (sampled base N)).trans
    ((show (sampled base N).quantumWires = base.quantumWires from rfl).trans sameWires)

/-- The original freshly sampled parameter is read beneath the first packed destination. -/
def storedParameter :
    CInputRef (next base N) (Circuit.ProductTag.Parameter (modulusBits N)) := by
  let source : CInputRef (sampled base N) (ParameterShape N) :=
    .storage (ShorStyle.Canonical.Sampler.Retained.parameterRef base N).toCStorageRef
  let original := source.underRetained (sampled base N).canonicalFreshKey (packedShape N)
    (sampled base N).canonicalFreshKey_fresh
  exact original

private def sampledCell (cell : CWriteRef base (.finite 2)) :
    CWriteRef (sampled base N) (.finite 2) :=
  (cell.underRetained base.canonicalFreshKey (.bits (residueSamplingBits N))
    base.canonicalFreshKey_fresh).underRetained
      (ShorStyle.Canonical.Sampler.Retained.sampleContext base N).canonicalFreshKey
      (ParameterShape N)
      (ShorStyle.Canonical.Sampler.Retained.sampleContext base N).canonicalFreshKey_fresh

private def cells (original : Fin (measurementBits N) → CWriteRef base (.finite 2))
    (index : Fin (measurementBits N)) : CWriteRef (next base N) (.finite 2) :=
  (sampledCell base N (original index)).underRetained (sampled base N).canonicalFreshKey
    (packedShape N) (sampled base N).canonicalFreshKey_fresh

private def withFirst (word : Fin (2 ^ modulusBits N)) : (ParameterShape N).Value :=
  .product (.unsignedWord word) (.product (.bit false)
    (.unsignedWord ⟨0, pow_pos (by decide) _⟩))

private lemma originalCoefficients (raw : (ParameterShape N).Value) :
    let picked := withFirst N (Circuit.ProductTag.wordIndex raw.first)
    parameterUnit picked = parameterUnit raw ∧ parameterTarget picked = parameterTarget raw := by
  cases raw with
  | product word _ =>
    cases word
    exact ⟨rfl, rfl⟩

variable (sameWires : base.quantumWires =
  (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)

private def unitaryArm (generator target : (ZMod N)ˣ) :
    Circuit RuntimeRound.Fixed.model (next base N) (next base N) :=
  .unitary (RuntimePlacement.memberProgram (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (nextWires base N sameWires) N generator target)

def arm (word : Fin (2 ^ modulusBits N)) :
    Circuit RuntimeRound.Fixed.model (next base N) (next base N) :=
  unitaryArm base N sameWires (parameterUnit (withFirst N word))
    (parameterTarget (withFirst N word))

lemma arm_eq_original (raw : (ParameterShape N).Value) :
    arm base N sameWires (Circuit.ProductTag.wordIndex raw.first) =
      unitaryArm base N sameWires (parameterUnit raw) (parameterTarget raw) :=
  congrArg₂ (unitaryArm base N sameWires) (originalCoefficients N raw).1
    (originalCoefficients N raw).2

def selected : Circuit RuntimeRound.Fixed.model (next base N) (next base N) :=
  Circuit.ProductFieldCases.code (width := modulusBits N) (storedParameter base N)
    (arm base N sameWires)

def selectedPaths : (selected base N sameWires).Path ≃
    (Σ raw : (Circuit.ProductTag.Parameter (modulusBits N)).Value,
      (arm base N sameWires (Circuit.ProductTag.wordIndex raw.first)).Path) := by
  let operand := storedParameter base N
  let arms := arm base N sameWires
  change (Circuit.ProductFieldCases.code operand arms).Path ≃
    (Σ raw : (Circuit.ProductTag.Parameter (modulusBits N)).Value,
      (arms (Circuit.ProductTag.wordIndex raw.first)).Path)
  exact Circuit.ProductFieldCases.paths operand arms

lemma selected_size : (selected base N sameWires).size =
    2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) +
      Circuit.WordTree.armSize (modulusBits N) (fun label =>
        arm base N sameWires (Circuit.ProductFieldCases.wordEquiv (modulusBits N) label)) := by
  let operand := storedParameter base N
  let arms := arm base N sameWires
  change (Circuit.ProductFieldCases.code operand arms).size =
    2 ^ modulusBits N + 1 + 4 * (modulusBits N + 1) +
      Circuit.WordTree.armSize (modulusBits N) (Circuit.ProductFieldCases.fromLabels arms)
  exact Circuit.ProductFieldCases.code_size operand arms

private def readPackReset (original : Fin (measurementBits N) → CWriteRef base (.finite 2)) :
    Circuit RuntimeRound.Fixed.model (next base N) (next base N) :=
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let wires := nextWires base N sameWires
  let out := RuntimeResults.head m ell width (sampled base N)
  .seq (Circuit.measurementSequence (RuntimeRound.Fixed.readouts m ell width wires
    (cells base N original)))
    (.seq (BitWord.instruction (RuntimeRound.Fixed.packing m ell width (cells base N original) out))
      (RuntimeRound.Fixed.resetReload m ell width wires N))

private def retainHead :
    Circuit RuntimeRound.Fixed.model (sampled base N) (next base N) :=
  Circuit.retain (model := RuntimeRound.Fixed.model) (sampled base N)
    (sampled base N).canonicalFreshKey (packedShape N) (sampled base N).canonicalFreshKey_fresh

/-- The original retained head destination, member, measurements, pack, and full reset. -/
def head (original : Fin (measurementBits N) → CWriteRef base (.finite 2)) :
    Circuit RuntimeRound.Fixed.model (sampled base N) (next base N) :=
  (retainHead base N).seq
    ((selected base N sameWires).seq (readPackReset base N sameWires original))

lemma head_size (original : Fin (measurementBits N) → CWriteRef base (.finite 2)) :
    (head base N sameWires original).size =
      1 + 1 + (1 + (selected base N sameWires).size +
        (readPackReset base N sameWires original).size) := by
  let allocation := retainHead base N
  let dispatch := selected base N sameWires
  let suffix := readPackReset base N sameWires original
  change 1 + allocation.size + (1 + dispatch.size + suffix.size) = _
  have allocation_size : allocation.size = 1 := rfl
  rw [allocation_size]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
