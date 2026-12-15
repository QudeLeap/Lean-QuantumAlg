/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Algorithms.SuperdenseCoding.Word
public import QuantumAlg.Core.Algorithm
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Program
import all QuantumAlg.Core.Execution.Output

/-! # The actual paid message encoder, fixed decoder and measured output -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

/-- The original native gates with the explicit stored-message operations. -/
public abbrev model : ExecutionModel := .quantum AlgorithmGate.model .empty BitWord.model .empty

/-- A fixed program uses the retained result cells for both stored input coordinates. -/
public def code (count : Nat) : Circuit model (context count) (context count) false :=
  nativeCode count

/-- Complete output retains every input, measured quantum system and real result cell. -/
public def algorithm (count : Nat) :
    Algorithm model (context count) (context count) (messageShape count) false where
  run := { code := code count, output := Output.all (context count) (.read (resultInput count)) }

end
end QuantumAlg.SuperdenseCoding.Execution
