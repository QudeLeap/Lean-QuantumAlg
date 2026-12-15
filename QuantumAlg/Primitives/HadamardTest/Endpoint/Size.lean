/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.HadamardTest.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.HadamardTest.Endpoint.Execution
import all QuantumAlg.Primitives.HadamardTest.Execution
import all QuantumAlg.Primitives.HadamardTest.Construction
import all QuantumAlg.Primitives.HadamardTest.Specification
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static syntax size and literal space of the complete native Hadamard test -/

namespace QuantumAlg.HadamardTest

open Execution UnitaryCircuit

noncomputable section

private lemma sourceCircuit_size (width : Nat) : (sourceCircuit width).size = 5 := rfl

/-- The complete circuit stores the preparation, physical placement, and retained readout. -/
lemma code_size (width : Nat) : (code width).size = 15 := by
  have placed : (nativeProgram width).size = 1 + (sourceCircuit width).size :=
    unitaryOfEqualWires_size _ _ (OwnedQubitPrefix.post_canonical_wires 1 width)
      (sourceCircuit width)
  have readoutSize : (readoutCode width).size = 3 := rfl
  simp only [code, beforeMeasurement, OwnedQubitPrefix.prepareCode, Circuit.circuit_seq_size,
    Circuit.circuit_prepareZero_size, Circuit.circuit_unitary_size, Circuit.circuit_retain_size,
    placed, sourceCircuit_size, readoutSize]

/-- The historical space function agrees with explicit counts over the original axes. -/
lemma spaceBudget_eq_literal (width : Nat) :
    spaceBudget width =
      SpacePool.ofCounts [(.classicalBits, 1), (.quantumSystems 2, 1 + width)] := by
  ext axis
  cases axis <;> simp [spaceBudget, SpacePool.spacePool_apply_ofCounts]

/-- Both native H gates, the query, preparation and the retained readout are stored. -/
public lemma algorithm_codeSize (width : Nat) :
    (algorithm width).run.code.size = 15 := by
  exact code_size width

end

end QuantumAlg.HadamardTest
