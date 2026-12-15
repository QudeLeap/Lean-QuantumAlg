/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Problem
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Util.EllipticCurve
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Contract
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Layout.Curve

/-! # Fixed prime, public capacities and a single run for every valid curve record -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open Execution ClassicalRoutines.EllipticCurve PrimeFieldShortWeierstrass
open Arithmetic.Point.Window.Query.Sparse.Source

namespace Execution

/-- The borrowed record has the same encoding for every admitted curve. -/
public def inputContext (w s : Nat) : RuntimeCtx .quantum :=
  Input.Context.pre .quantum w s

/-- Only a positive retry count allocates the quantum bank. -/
public def outputContext (w s count : Nat) : RuntimeCtx .quantum :=
  sparseRetryOutputContext (inputContext w s) w s (Input.Context.quantumWires .quantum w s) count

end Execution

/-- The least nonnegative retry count obtained from the certified quarter floor. -/
public def rounds (failure : ℝ) : Nat := window_retry_count failure

/-- Generate a program once for the declared field and scalar capacities.
    The borrowed record supplies the curve, base point, target and subgroup order. -/
public def algorithmAt (p w s : Nat) (count : Nat)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) :
    Algorithm (.quantum AlgorithmGate.model .empty BitWord.model)
      (Execution.inputContext w s) (Execution.outputContext w s count)
      (.option (.unsignedWord (s + 4))) where
  run := FixedPrime.run ⟨p, w, prime, large, fits⟩ s count

/-- The error-calibrated algorithm uses the very same program generator. -/
public def algorithm (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) :
    Algorithm (.quantum AlgorithmGate.model .empty BitWord.model)
      (Execution.inputContext w s) (Execution.outputContext w s (rounds failure))
      (.option (.unsignedWord (s + 4))) :=
  algorithmAt p w s (rounds failure) prime large fits

def fittedInput {p w s : Nat} (fits : p < 2 ^ w)
    (E : PrimeFieldShortWeierstrass p) (I : ECDLPInstance E)
    (order_le_capacity : I.subgroupOrder ≤ 2 ^ s) : Input.Witness w s where
  curve := ⟨⟨p, E.prime.two_le, fits.le⟩, E, ECDLP.Canonical.Layout.curveIsElliptic E⟩
  instanceData := I
  order_le_capacity := order_le_capacity

/-- The modulus and every positive block of the input must match the mathematical instance. -/
public def admittedInput (p w s : Nat) (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)
    (E : PrimeFieldShortWeierstrass p) (I : ECDLPInstance E)
    (order_le_capacity : I.subgroupOrder ≤ 2 ^ s)
    (state : ExecutionState (Store (Execution.inputContext w s))
      (Execution.inputContext w s).register) : Prop :=
  FixedPrime.domain ⟨p, w, prime, large, fits⟩ s (fittedInput fits E I order_le_capacity) state

end

end QuantumAlg.EllipticCurve.LogicalResources
