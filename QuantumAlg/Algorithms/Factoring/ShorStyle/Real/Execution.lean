/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Reference
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Model
public import QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Reference

/-! # The actual borrowed-modulus Shor execution and its final live frame -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget

noncomputable section

/-- Fixed capacity and phase width declare the one ordinary native service. -/
public abbrev executionModel (width : Nat) : ExecutionModel :=
  .quantum AlgorithmGate.model (Canonical.DeclaredSource.model width (2 * width))
    BitWord.model .empty

/-- Full live storage after the chronological attempts at the chosen capacity and target. -/
@[expose] public def post (width : Nat) (η : Real) : RuntimeCtx .quantum :=
  CapacityInput.finalContext width η

/-- The actual capacity run consumes the original input and has just one final result pack. -/
public def algorithm (width : Nat) (positive : 0 < width) (η : Real) :
    Algorithm (executionModel width) (CapacityInput.pre width) (post width η)
      (.option (.unsignedWord width)) :=
  ⟨CapacityInput.run width positive η⟩

end

end QuantumAlg.Factoring.ShorStyle.RealTarget
