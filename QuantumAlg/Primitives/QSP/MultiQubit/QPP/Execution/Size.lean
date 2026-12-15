/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QSP.MultiQubit.QPP.Execution.Results
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.QSP.MultiQubit.QPP.Execution.Results
import all QuantumAlg.Primitives.QSP.MultiQubit.QPP.Execution.Context
import all QuantumAlg.Primitives.QSP.MultiQubit.QPP.Native
import all QuantumAlg.Primitives.QSP.MultiQubit.QPP.Signal
import all QuantumAlg.Core.Algorithm.Unitary.Endpoint
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static size of the selected QPP word and its complete execution -/

namespace QuantumAlg.QSP.MultiQubit.QPP.Execution

noncomputable section

/-- The public QPP execution additionally stores its placement and unitary constructor. -/
public lemma algorithm_codeSize {L : Nat} (n : Nat)
    {coeff : Fin (2 * L + 1) → ℂ} (source : TrigonometricPolynomialBound L coeff) :
    (algorithm n source).run.code.size = 7 + 12 * L := by
  have wordSize := qpp_word_size n source
  have placed : (program n source).size = 1 + (word n source).size :=
    QuantumAlg.Execution.unitaryOfEqualWires_size (Native.layout n) (context n).quantumLayout
      (context_wires n) (word n source)
  change 1 + (program n source).size = 7 + 12 * L
  omega

end

end QuantumAlg.QSP.MultiQubit.QPP.Execution
