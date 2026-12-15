/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Circuit
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored syntax of the physical Shor query shared by the original and capacity layouts -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

/-- The Hadamard word, single stored-base call and inverse Fourier word have fixed syntax. -/
def fixedQuerySize (width : Nat) : Nat :=
  QuantumFourierTransform.Native.inverseCodeSize (2 * width) + 4 * width + 10

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma initialWord_size (width : Nat) :
    (DeclaredSource.initialLayer width (2 * width)).size = 4 * width + 2 := by
  let word := Gate.HadamardLayer.circuit (DeclaredSource.model width (2 * width)) (2 * width)
  have wordSize : word.size = 2 * (2 * width) + 1 :=
    Gate.HadamardLayer.circuit_size _ _
  have embedded : (DeclaredSource.initialLayer width (2 * width)).size = 1 + word.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size width word
  rw [embedded, wordSize]
  omega

private lemma fourierWord_size_le (width : Nat) :
    (DeclaredSource.readoutLayer width (2 * width)).size ≤
      QuantumFourierTransform.Native.inverseCodeSize (2 * width) + 1 := by
  let word := QuantumFourierTransform.Native.inverseCircuit
    (DeclaredSource.model width (2 * width)) (2 * width)
  have bounded : word.size ≤ QuantumFourierTransform.Native.inverseCodeSize (2 * width) :=
    QuantumFourierTransform.Native.inverseCircuit_size_le _ _
  have embedded : (DeclaredSource.readoutLayer width (2 * width)).size = 1 + word.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size width word
  rw [embedded]
  omega

private lemma query_prepare_size
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityQuery.prepare wires).size = 4 * width + 4 := by
  let word := DeclaredSource.initialLayer width (2 * width)
  let placed := unitaryOfEqualWires (CapacityQuery.layout width) ctx.quantumLayout wires word
  have embedded : placed.size = 1 + word.size :=
    unitaryOfEqualWires_size (CapacityQuery.layout width) ctx.quantumLayout wires word
  have raw : word.size = 4 * width + 2 := initialWord_size width
  change 1 + placed.size = _
  rw [embedded, raw]
  omega

private lemma query_transform_size_le
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (CapacityQuery.transform wires).size ≤
      QuantumFourierTransform.Native.inverseCodeSize (2 * width) + 3 := by
  let word := DeclaredSource.readoutLayer width (2 * width)
  let placed := unitaryOfEqualWires (CapacityQuery.layout width) ctx.quantumLayout wires word
  have embedded : placed.size = 1 + word.size :=
    unitaryOfEqualWires_size (CapacityQuery.layout width) ctx.quantumLayout wires word
  have raw : word.size ≤ _ := fourierWord_size_le width
  change 1 + placed.size ≤ _
  rw [embedded]
  omega

/-- This independent bound counts the original physical program, for every stored base. -/
lemma fixedQuery_size_le (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width)) :
    (CapacityQuery.code wires base).size ≤ fixedQuerySize width := by
  have prepared := query_prepare_size wires
  have transformed := query_transform_size_le wires
  change 1 + (1 + (CapacityQuery.prepare wires).size + 1) +
    (CapacityQuery.transform wires).size ≤ _
  unfold fixedQuerySize
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
