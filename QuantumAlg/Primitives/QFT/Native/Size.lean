/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QFT.Native.Inverse
public import QuantumAlg.Primitives.QFT.Source.Size
public import QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Primitives.QFT.Native
import all QuantumAlg.Primitives.QFT.Native.Inverse
import all QuantumAlg.Primitives.QFT.Lowering
import all QuantumAlg.Components.Gates.ControlledPhase.Construction
import all QuantumAlg.Components.Gates.ControlledPhase.Semantics
import all QuantumAlg.Components.Gates.Swap
import all QuantumAlg.Core.Base.UnitaryCircuit.Realization.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Refinement

/-!
# Independent static bounds for the actual native Fourier words

Every source occurrence is replaced by its complete placed native word.
The largest replacement has eleven nodes, including macro and placement.
The actual oracle-free adjoint then uses the complete-tree bound that also
accounts for any indexed-product reversal nodes. Budgets depend only on width.
-/

namespace QuantumAlg.QuantumFourierTransform.Native

noncomputable section

private lemma nativeReplacement_size_le (oracles : OracleModel)
    {count : Nat} {layout : QuantumLayout count}
    (application : GateModel.Application FourierGate.model layout) :
    ((Lowering.instructions oracles).native application).circuit.size ≤ 11 := by
  change (UnitaryCircuit.placeAt _ _ _ _
    (Lowering.localRealization oracles application.occurrence.token).circuit).size ≤ 11
  rw [UnitaryCircuit.unitaryCircuit_placeAt_size]
  rcases application with ⟨⟨token, placement⟩, embedding⟩
  cases token with
  | hadamard => change 1 + 2 ≤ 11; decide
  | controlledPhase angle => change 1 + 10 ≤ 11; decide
  | swap => change 1 + 6 ≤ 11; decide

/-- Closed width-only upper bound for the complete lowered forward tree. -/
public def forwardCodeSize (n : Nat) : Nat := 11 * Source.codeSize n

/-- Closed width-only upper bound for the complete actual inverse tree. -/
public def inverseCodeSize (n : Nat) : Nat := 22 * Source.codeSize n

/-- Actual instruction refinement retains every source and replacement constructor. -/
public lemma circuit_size_le (oracles : OracleModel) (n : Nat) :
    (circuit oracles n).size ≤ forwardCodeSize n := by
  rw [qftNative_circuit_eq_refine]
  calc
    _ ≤ 11 * (Source.circuit .empty n).size :=
      UnitaryCircuit.refine_size_le (Source.circuit .empty n)
        (Lowering.instructions oracles) 11 (by decide)
        (nativeReplacement_size_le oracles)
        (fun application => False.elim
          (OracleModel.Occurrence.no_empty_oracle_occurrence application.occurrence))
    _ = forwardCodeSize n := by rw [Source.circuit_size]; rfl

/-- The complete generated inverse includes every real reversal and placement node. -/
public lemma inverseCircuit_size_le (oracles : OracleModel) (n : Nat) :
    (inverseCircuit oracles n).size ≤ inverseCodeSize n := by
  have inverse := AlgorithmGate.oracleFreeAdjoints_size_le oracles (circuit .empty n)
  have forward := circuit_size_le .empty n
  change (inverseCircuit oracles n).size + 1 ≤ 2 * (circuit .empty n).size at inverse
  unfold forwardCodeSize at forward
  unfold inverseCodeSize
  omega

end

end QuantumAlg.QuantumFourierTransform.Native
