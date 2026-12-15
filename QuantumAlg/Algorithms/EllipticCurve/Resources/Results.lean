/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.Resources
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Bounds
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Guarantees
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Work
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Space
import all QuantumAlg.Algorithms.EllipticCurve.Resources
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Execution

/-! # The named fixed-prime solver and ordinary clients of its specification -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open QuantumAlg.Execution PrimeFieldShortWeierstrass

/-- The existential statement is witnessed by the specified program generator. -/
public lemma algorithm_solves (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) (positive : 0 < failure) :
    (algorithm p w s failure prime large fits).Solves
      (problem p w s failure prime large fits) :=
  complete_correct p w s failure prime large fits positive

/-- Supply the mathematical input, including its field and subgroup order bounds. -/
public def witness (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)
    (E : PrimeFieldShortWeierstrass p) (I : ECDLPInstance E)
    (order_le_capacity : I.subgroupOrder ≤ 2 ^ s) :
    (problem p w s failure prime large fits).Witness :=
  fittedInput fits E I order_le_capacity

/-- Both premises used by every field of the solver's correctness proof. -/
public lemma admits (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)
    (E : PrimeFieldShortWeierstrass p) (I : ECDLPInstance E)
    (order_le_capacity : I.subgroupOrder ≤ 2 ^ s)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {R : Register} (input : OracleInput .empty (Execution.inputContext w s) R)
    (valid : admittedInput p w s prime large fits E I order_le_capacity input.caller.localState) :
    let P := problem p w s failure prime large fits
    let W := witness p w s failure prime large fits E I order_le_capacity
    P.valid environment W input.caller.localState ∧
      P.initialization environment W input.localState :=
  ⟨valid, trivial⟩

end

end QuantumAlg.EllipticCurve.LogicalResources
