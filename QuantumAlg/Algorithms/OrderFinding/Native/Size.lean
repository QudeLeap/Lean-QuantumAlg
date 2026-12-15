/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Native
public import QuantumAlg.Components.Gates.Hadamard.Layer.Size
public import QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Algorithms.OrderFinding.Native
import all QuantumAlg.Components.Oracle.UnitarySource.Circuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-!
# Complete syntax bound for the native order-finding source word

The actual Hadamard tree, granted query, full inverse Fourier expansion and
both physical prefix embeddings remain counted. The bound depends only on
the declared phase width, independently of modulus, base and interpretation.
-/

namespace QuantumAlg.OrderFinding.Native

noncomputable section

/-- Independent dimension-only allowance for the complete native source word. -/
public def codeSize (t : Nat) : Nat :=
  QuantumFourierTransform.Native.inverseCodeSize t + 2 * t + 6

/-- Every actual source word fits the full native tree allowance. -/
public lemma circuit_size_le (t width : Nat) :
    (circuit t width).size ≤ codeSize t := by
  rw [circuit, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_seq_size, initialLayer, readoutLayer,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size]
  have hadamard := Gate.HadamardLayer.circuit_size (sourceModel t width) t
  have fourier := QuantumFourierTransform.Native.inverseCircuit_size_le (sourceModel t width) t
  change 1 + (1 + (1 + (Gate.HadamardLayer.circuit (sourceModel t width) t).size) + 1) +
      (1 + (QuantumFourierTransform.Native.inverseCircuit (sourceModel t width) t).size) ≤
    QuantumFourierTransform.Native.inverseCodeSize t + 2 * t + 6
  omega

end

end QuantumAlg.OrderFinding.Native
