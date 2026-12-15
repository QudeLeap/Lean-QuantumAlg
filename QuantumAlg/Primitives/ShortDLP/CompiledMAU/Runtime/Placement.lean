/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement.Bank
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary

/-! # Placement of the original two-exponentiation member program -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimePlacement

noncomputable section

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)

/-- The actual compiled two-exponentiation member acts on the same runtime bank. -/
def memberProgram (N : Nat) (generator target : (ZMod N)ˣ) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  Execution.unitaryOfEqualWires (runtimeLayout m ell width) ctx.quantumLayout
    (layoutWires m ell width sameWires)
    (compiledCircuit m ell width N generator target)

/-- Full-bank placement preserves every actual native and oracle event. -/
lemma shortDLP_runtimeMember_eventTrace (N : Nat) (generator target : (ZMod N)ˣ)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (memberProgram m ell width sameWires N generator target).eventTrace operations services =
      (compiledCircuit m ell width N generator target).eventTrace operations services :=
  Execution.unitaryOfEqualWires_trace _ _ _ _ operations services

variable {environment : OracleModel.empty.Interpretation}

/-- A placed member's exact matrix uses the same source input and output labels. -/
lemma shortDLP_runtimeMember_matrix_entry (N : Nat) (generator target : (ZMod N)ˣ)
    (row column : ctx.register.Index) :
    (memberProgram m ell width sameWires N generator target).matrix environment row column =
      (compiledCircuit m ell width N generator target).binaryMatrix environment
        (basisEquiv m ell width sameWires row) (basisEquiv m ell width sameWires column) := by
  rw [memberProgram, Execution.unitaryOfEqualWires_matrix]
  let corresponding : (runtimeLayout m ell width).register.Index ≃ ctx.register.Index :=
    Execution.basisOfEqualWires (runtimeLayout m ell width)
      ctx.quantumLayout (layoutWires m ell width sameWires)
  let sourceBasis : (runtimeLayout m ell width).register.Index ≃
      (Qubits (totalQubits (registerParameters m ell width))).Index :=
    (QubitLayout.canonical (totalQubits (registerParameters m ell width))).basisEquiv
  change (compiledCircuit m ell width N generator target).matrix environment
      (corresponding.symm row) (corresponding.symm column) =
    (compiledCircuit m ell width N generator target).matrix environment
      (sourceBasis.symm (sourceBasis (corresponding.symm row)))
      (sourceBasis.symm (sourceBasis (corresponding.symm column)))
  exact congrArg₂ (fun first second : (runtimeLayout m ell width).register.Index =>
    (compiledCircuit m ell width N generator target).matrix environment first second)
    (sourceBasis.symm_apply_apply (corresponding.symm row)).symm
    (sourceBasis.symm_apply_apply (corresponding.symm column)).symm


end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimePlacement
