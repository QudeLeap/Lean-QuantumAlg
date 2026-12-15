/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Refinement
public import QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Refinement
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-!
# Static size of actual instruction substitution

A uniform bound on each actual replacement tree scales the complete original
syntax. Internal nodes and every stored branch remain counted, independently
of runtime repetition counts or any chosen source interpretation.
-/

namespace QuantumAlg.UnitaryCircuit
open scoped BigOperators
noncomputable section

variable {sourceGates targetGates : GateModel} {sourceOracles targetOracles : OracleModel}

private lemma realizeSequence_size_le
    (implementations :
      InstructionRealizations sourceGates sourceOracles targetGates targetOracles)
    (factor : Nat) (positive : 1 ≤ factor)
    (nativeBound : ∀ {count : Nat} {layout : QuantumLayout count}
      (application : GateModel.Application sourceGates layout),
      (implementations.native application).circuit.size ≤ factor)
    (queryBound : ∀ {count : Nat} {layout : QuantumLayout count}
      (application : OracleModel.Application sourceOracles layout),
      (implementations.query application).circuit.size ≤ factor)
    {count : Nat} {layout : QuantumLayout count}
    (sequence : UnitarySequence sourceGates sourceOracles layout) :
    (realizeSequence implementations sequence).circuit.size ≤ factor * sequence.size := by
  induction sequence with
  | id => simpa only [realizeSequence, unitaryCircuit_identity_size,
      UnitarySequence.size, Nat.mul_one] using positive
  | leaf leaf =>
      cases leaf with
      | gate application => simpa only [realizeSequence, realizeLeaf,
          UnitarySequence.size, Nat.mul_one] using nativeBound application
      | oracle application => simpa only [realizeSequence, realizeLeaf,
          UnitarySequence.size, Nat.mul_one] using queryBound application
  | seq left right leftIH rightIH =>
      simp only [realizeSequence, unitaryCircuit_seq_size, UnitarySequence.size,
        Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add positive leftIH) rightIH
  | embed placement body bodyIH =>
      simp only [realizeSequence, unitaryCircuit_embed_size, UnitarySequence.size,
        Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add positive bodyIH
  | parallel left right leftPlacement rightPlacement disjoint leftIH rightIH =>
      simp only [realizeSequence, unitaryCircuit_parallel_size, UnitarySequence.size,
        Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add positive leftIH) rightIH
  | iterate repetitions body bodyIH =>
      simp only [realizeSequence, unitaryCircuit_iterate_size, UnitarySequence.size,
        Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add positive bodyIH
  | indexedProduct label steps start step startIH stepIH =>
      simp only [realizeSequence, unitaryCircuit_indexedProduct_size, UnitarySequence.size,
        Nat.mul_add, Nat.mul_one, Finset.mul_sum]
      exact Nat.add_le_add (Nat.add_le_add positive startIH)
        (Finset.sum_le_sum fun index _ => stepIH index)
  | macroCall name body bodyIH =>
      simp only [realizeSequence, unitaryCircuit_macroCall_size, UnitarySequence.size,
        Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add positive bodyIH

/-- Bounds on the actual replacement words bound every node of the actual substituted tree. -/
public lemma refine_size_le {count : Nat} {layout : QuantumLayout count}
    (source : UnitaryCircuit sourceGates sourceOracles layout)
    (implementations :
      InstructionRealizations sourceGates sourceOracles targetGates targetOracles)
    (factor : Nat) (positive : 1 ≤ factor)
    (nativeBound : ∀ {count : Nat} {layout : QuantumLayout count}
      (application : GateModel.Application sourceGates layout),
      (implementations.native application).circuit.size ≤ factor)
    (queryBound : ∀ {count : Nat} {layout : QuantumLayout count}
      (application : OracleModel.Application sourceOracles layout),
      (implementations.query application).circuit.size ≤ factor) :
    (source.refine implementations).size ≤ factor * source.size :=
  realizeSequence_size_le implementations factor positive nativeBound queryBound source.sequence

end
end QuantumAlg.UnitaryCircuit
