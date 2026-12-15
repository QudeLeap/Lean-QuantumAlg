/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QFT.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
public import QuantumAlg.Primitives.QFT.Source.Size
import all QuantumAlg.Primitives.QFT.Endpoint.Execution
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Stored size of the complete source QFT execution -/

namespace QuantumAlg.QuantumFourierTransform

/-- The source syntax, equal-wire placement and one execution wrapper are all counted. -/
public lemma algorithm_codeSize (n : Nat) :
    (algorithm n).run.code.size = 2 + Source.codeSize n := by
  have word : (program n).size = 1 + (Source.circuit .empty n).size := by
    exact Execution.unitaryOfEqualWires_size (layout n) (inputContext n).quantumLayout
      (layout_wires_eq_context n) (Source.circuit .empty n)
  have source := Source.circuit_size .empty n
  change 1 + (program n).size = 2 + Source.codeSize n
  omega

end QuantumAlg.QuantumFourierTransform
