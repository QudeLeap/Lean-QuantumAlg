/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Runtime
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Preparation

/-! # The original prepared shared-EEA execution -/

namespace QuantumAlg.MAU.Inversion.SharedEEA

noncomputable section

/-- Two supplied owned n-qubit words: the input residue and the arbitrary XOR target. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .quantum :=
  InversePreparation.before width

/-- Both supplied words and every actually prepared shared-frame auxiliary remain live. -/
@[reducible] public def outputContext (width : Nat) : RuntimeCtx .quantum :=
  InversePreparation.after width

/-- The two words are read through their exact actual wire basis correspondence. -/
public def inputWords (width : Nat) (basis : (inputContext width).register.Index) :
    Fin (2 ^ width) × Fin (2 ^ width) :=
  InversePreparation.inputBasisEquiv width basis

/-- Execute fixed preparation and the modulus-selected unitary, exposing every live system. -/
public def algorithm (modulus : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (inputContext modulus.size) (outputContext modulus.size) .unit where
  run :=
    { code := InverseRuntime.code modulus
      output := Output.all (outputContext modulus.size) .unit }

end

end QuantumAlg.MAU.Inversion.SharedEEA
