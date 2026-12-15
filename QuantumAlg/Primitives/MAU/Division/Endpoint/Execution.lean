/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Primitives.MAU.Division.SharedEEA.Execution.State
import all QuantumAlg.Primitives.MAU.Division.SharedEEA.Execution.Resources

/-!
# Complete modular-add division for every positive modulus and unit denominator

The original modular-add Data action is implemented by actual fixed auxiliary
preparation and complete shared-EEA compute, variable product accumulation,
and the identical full uncomputation. The supplied numerator, arbitrary target,
and original flag remain physical owned systems. Every valid mixed or coherent
input and arbitrary external-reference extension is covered. The source's prime
inversion construction is extended here to general positive unit domains;
this endpoint is a project composition, with independent conservative bounds.
-/

namespace QuantumAlg.MAU.Division

noncomputable section

open SharedEEA

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual supplied denominator, numerator, arbitrary modular target, and original live flag. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .quantum :=
  ExecutionLayout.before width

/-- All supplied systems and every actually prepared EEA auxiliary remain owned and live. -/
@[reducible] public def outputContext (width : Nat) : RuntimeCtx .quantum :=
  ExecutionLayout.after width

/-- Read every original data field through its exact actual physical basis correspondence. -/
public def inputFields (width : Nat) (basis : (inputContext width).register.Index) :
    Fin (2 ^ width) × ((Fin (2 ^ width) × Fin (2 ^ width)) × Bool) :=
  ExecutionLayout.inputBasisEquiv width basis

/-- Execute one fixed preparation and the complete modulus-selected native body, retaining all
  keys. -/
public def algorithm (modulus : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (inputContext modulus.size) (outputContext modulus.size) .unit where
  run :=
    { code := ExecutionRuntime.code modulus
      output := Output.all (outputContext modulus.size) .unit }

end

end QuantumAlg.MAU.Division
