/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Zero
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Borrowed.NoQuantum
import all QuantumAlg.Core.Algorithm.AlgorithmRun.FixedOutput
import all QuantumAlg.Core.Execution.Basis.Seeded.Record.Cleanup
import all QuantumAlg.Core.Execution.Borrowed

/-! # The checked scalar and zero bank remain joint with the original caller and reference -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Sampling.Recovery

noncomputable section

variable (F : Field) (s rounds : Nat) (env : model.Environment)
  {R : Register} (input : OracleInput .empty (pre F s) R)

/-- Both exits read the retained optional scalar at the head of the final record. -/
def resultCell : (count : Nat) → OutputRead (post F s count) (retryOutputShape s)
  | 0 => .read (.storage (retryOutputRef (pre F s) s).toCStorageRef)
  | _ + 1 => .read (.storage (finalCell (pre F s) F.w s (empty F s)).toCStorageRef)

lemma run_result : (run F s rounds).output.result = resultCell F s rounds := by
  cases rounds <;> rfl

lemma restores : (run F s rounds).RestoresBorrowed env input :=
  AlgorithmRun.restoresBorrowed_of_noBorrowedQuantum (environment := env)
    (run F s rounds) (no_borrowed_quantum F s) input

private def zeroSeed :
    (post F s rounds).quantumLayout.SelectedBasis (post F s rounds).borrowedSelectionᶜ :=
  let ctx := post F s rounds
  ctx.quantumLayout.restrictSelectedBasis ctx.borrowedSelectionᶜ (zeroBank ctx)

def zeroRequirement : StateRequirement (pre F s) (post F s rounds) :=
  StateRequirement.marginal (post F s rounds).borrowedSelectionᶜ (resultCell F s rounds)
    (fun _ _ => .pure (NormalizedVector.ket (zeroSeed F s rounds)))

private lemma reinitialized :
    Circuit.ReinitializedAt (run F s rounds).code env (zeroSeed F s rounds) := by
  let code := (run F s rounds).code
  have owned := (Circuit.borrowedQuantumWires_preserved code).trans (no_borrowed_quantum F s)
  refine BasisSeeded.reinitializedAt_of_holds code env (zeroBank (post F s rounds)) ?_ owned
  intro reference history _ state
  exact hybrid_all_outputs_zero (pre F s) F.w s (empty F s) F.params F.within F.odd
    F.nontrivial (Reflection.Sparse.fastProgram F.params F.within) env (source F s) rounds state

/-- Every outcome, including a miss and the zero-round case, meets the terminal requirement. -/
lemma output_requirement :
    (zeroRequirement F s rounds).Holds input.caller
      ((run F s rounds).finalState env R input.state) :=
  AlgorithmRun.stateRequirement_of_reinitializedAt (run F s rounds) env (zeroSeed F s rounds)
    (reinitialized F s rounds env) (resultCell F s rounds) input

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
