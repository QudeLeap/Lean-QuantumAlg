/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.GateModel.Algorithm
public import Mathlib.Data.Nat.Prime.Defs
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Multiplication

/-! # The original measured in-place execution -/

namespace QuantumAlg.MeasuredUncompute.InPlaceMultiplication

noncomputable section

open Execution MAU.Inversion.SharedEEA

/-- The original two owned words retain their actual physical identities. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .quantum :=
  InversePreparation.before width

/-- Every original word, shared-frame auxiliary and finite measurement cell remains live. -/
@[reducible] public def outputContext (width : Nat) : RuntimeCtx .quantum :=
  NumeratorMeasurement.context width

/-- The single actual circuit exposes all live storage and reads its real measurement results. -/
public def algorithm (modulus : Nat) (prime : Nat.Prime modulus) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (inputContext modulus.size) (outputContext modulus.size)
      (.fixedVector modulus.size (.finite 2)) where
  run := { code := code modulus prime, output := output modulus.size }

end

end QuantumAlg.MeasuredUncompute.InPlaceMultiplication
