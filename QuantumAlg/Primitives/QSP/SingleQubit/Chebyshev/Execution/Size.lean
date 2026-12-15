/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QSP.SingleQubit.Chebyshev.Execution.Program
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.QSP.SingleQubit.Chebyshev.Execution.Program
import all QuantumAlg.Primitives.QSP.SingleQubit.Chebyshev.Construction
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size

/-!
# Stored size of a reflection-convention QSP word

Each native gate retains its descriptive macro node. Every signal-processing
pair and its insertion into the ordered word contribute sequential nodes.
The physical placement and enclosing execution node are both counted.
-/

namespace QuantumAlg.ReflectionBasedQuantumSignalProcessing

noncomputable section

private lemma one_size (name : String) (operator : UnitaryOperator (Qubits 1)) :
    (one name operator).size = 2 := rfl

private lemma fold_size (phases : List Real) (x : Real)
    (hx : x ∈ Set.Icc (-1 : Real) 1)
    (start : UnitaryCircuit AlgorithmGate.model .empty layout) :
    (phases.foldl (fun accumulated φ => (step x φ hx).seq accumulated) start).size =
      6 * phases.length + start.size := by
  induction phases generalizing start with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
  | cons φ tail ih =>
      rw [List.foldl_cons, ih]
      simp only [step, UnitaryCircuit.unitaryCircuit_seq_size, one_size, List.length_cons]
      omega

/-- Every stored gate, macro and sequence contributes to the literal phase word. -/
lemma circuit_size (φ₀ : Real) (φs : List Real) (x : Real)
    (hx : x ∈ Set.Icc (-1 : Real) 1) :
    (circuit φ₀ φs x hx).size = 6 * φs.length + 2 := by
  rw [circuit, fold_size, one_size]

namespace Execution

/-- The complete execution additionally stores its physical placement and unitary node. -/
public lemma algorithm_codeSize (φ₀ : Real) (φs : List Real) (x : Real)
    (hx : x ∈ Set.Icc (-1 : Real) 1) :
    (algorithm φ₀ φs x hx).run.code.size = 6 * φs.length + 4 := by
  have placed : (program φ₀ φs x hx).size = 1 + (circuit φ₀ φs x hx).size := by
    unfold program
    exact QuantumAlg.Execution.unitaryOfEqualWires_size _ _ _ _
  have word := circuit_size φ₀ φs x hx
  change 1 + (program φ₀ φs x hx).size = 6 * φs.length + 4
  omega

end Execution

end

end QuantumAlg.ReflectionBasedQuantumSignalProcessing
