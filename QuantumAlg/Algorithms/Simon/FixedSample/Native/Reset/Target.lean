/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset.Layout
import all QuantumAlg.Core.Execution.Measurement.Cells.Bank
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator

/-!
# Simon register halves in the original complete owned bank

The target descriptor uses the original prepared two-register entry beneath
the existing retained measurement cells. Its positions coincide with the
physical positions already used by the two reset measurement batches.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset

open Execution Gate.ClassicalMask

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n count : Nat)

/-- The original two-register bank remains below all existing finite outcome cells. -/
def ownedBank : OwnedBank (context base noQuantum n count) :=
  MeasurementCells.ownedBank
    (OwnedBank.prepared (slots base n count) (slots base n count).canonicalFreshKey
      (bankLayout n) (slots base n count).canonicalFreshKey_fresh
      (allocationDisjoint base noQuantum n count)) 2 n

/-- Logical positions of one half in the original two-register owned entry. -/
def bankPositions (half : Fin 2) : Fin n ↪ Fin (2 * n) where
  toFun index := finProdFinEquiv (half, index)
  inj' _ _ same := congrArg Prod.snd (finProdFinEquiv.injective same)

/-- One selected half, with the other half and every classical cell retained. -/
def target (half : Fin 2) : OwnedTarget (context base noQuantum n count) n :=
  (ownedBank base noQuantum n count).target (bankPositions n half) (fun _ => rfl)

/-- The direct correction and existing measurement sequence address the same physical qubits. -/
lemma target_contextPosition (half : Fin 2) (index : Fin n) :
    (target base noQuantum n count half).contextPosition index =
      positions base noQuantum n count half index := by
  apply OwnedTarget.ownedTarget_contextPosition_unique
  exact congrArg QuantumWire.identity
    (nativeSimon_wire_preserved n (nativeSimon_context_wires base noQuantum n count)
      (finProdFinEquiv (half, index)))

end

end QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset
