/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Resources
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Exact live space of the fixed short-DLP bank reset and reload -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

noncomputable section

/-- Exact temporary classical capacity allocated by the simultaneous bank reset. -/
def resetSpace (m ell width : Nat) : SpacePool .quantum :=
  totalQubits (registerParameters m ell width) • SpacePool.ofShape (.finite 2)

namespace Fixed

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)

include sameWires in
private lemma systemCount :
    ctx.systemCount = totalQubits (registerParameters m ell width) := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (RuntimePlacement.wireEquiv m ell width sameWires)).symm

/-- The reset and reload stage reaches exactly the complete bank of classical scratch cells. -/
lemma shortDLP_runtimeResetReload_resident (N : Nat)
    (path : (resetReload m ell width sameWires N).Path) :
    (resetReload m ell width sameWires N).peakResidentSpace path =
      resetSpace m ell width + ctx.residentSpace := by
  rcases path with ⟨resetPath, reloadPath⟩
  change ((ZReset.BankParallel.code
      (RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width sameWires)
      BitWord.model).seq
    (Circuit.unitary (allowAllocation := true) (operations := BitWord.model)
      (classicalOracles := .empty)
      (RuntimePlacement.reloadProgram m ell width sameWires N))).peakResidentSpace
      (resetPath, reloadPath) = _
  rw [Circuit.peakResidentSpace_seq, ZReset.BankParallel.code_peakResidentSpace,
    Circuit.peakResidentSpace_unitary,
    systemCount m ell width sameWires]
  exact SpacePool.max_eq_left (fun _ => Nat.le_add_left _ _)

/-- Those same simultaneous cells have auxiliary roles, with no extra quantum workspace. -/
lemma shortDLP_runtimeResetReload_auxiliary (N : Nat)
    (path : (resetReload m ell width sameWires N).Path) :
    (resetReload m ell width sameWires N).peakAuxiliarySpace path =
      resetSpace m ell width + ctx.auxiliarySpace := by
  rcases path with ⟨resetPath, reloadPath⟩
  change ((ZReset.BankParallel.code
      (RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width sameWires)
      BitWord.model).seq
    (Circuit.unitary (allowAllocation := true) (operations := BitWord.model)
      (classicalOracles := .empty)
      (RuntimePlacement.reloadProgram m ell width sameWires N))).peakAuxiliarySpace
      (resetPath, reloadPath) = _
  rw [Circuit.peakAuxiliarySpace_seq, ZReset.BankParallel.code_peakAuxiliarySpace,
    Circuit.peakAuxiliarySpace_unitary,
    systemCount m ell width sameWires]
  exact SpacePool.max_eq_left (fun _ => Nat.le_add_left _ _)

end Fixed

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
