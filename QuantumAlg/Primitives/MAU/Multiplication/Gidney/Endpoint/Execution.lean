/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Primitives.MAU.Multiplication.Gidney.Prepared.Layout
public import QuantumAlg.Primitives.MAU.Multiplication.WordAction
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Borrowed.Preservation
import all QuantumAlg.Core.Execution.Preparation.Borrowed
import all QuantumAlg.Core.Execution.Borrowed.Empty
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Prepared.Requirement
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Prepared.Resources

/-! # The original prepared unit multiplier -/

namespace QuantumAlg.MAU.Multiplication.Gidney

noncomputable section

open Execution.OwnedQubits

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Built-in elementary quantum gates, with no oracle access. -/
public abbrev model : ExecutionModel := .quantum AlgorithmGate.model .empty

/-- Prepare the auxiliary word, run the actual native multiplier, and retain every live entry. -/
public def algorithm (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : (ZMod modulus.val)ˣ) :
    Algorithm model (context width) (preparedContext width) .unit where
  run :=
    { code := preparedCode width modulus coefficient
      output := Output.all (preparedContext width) .unit }

/-- Both the supplied word and internally prepared word remain in the public output. -/
public lemma gidneyUnitMultiplication_output_listing (width : Nat)
    (modulus : Fin (2 ^ width + 1)) (coefficient : (ZMod modulus.val)ˣ) :
    (algorithm width modulus coefficient).run.output.listing = (preparedContext width).keys := (rfl)

end

end QuantumAlg.MAU.Multiplication.Gidney
