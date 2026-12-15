/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure

/-! # Observations preserved on actual positive store fibers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution ClassicalRoutines.EllipticCurve.CandidateCheck.Native

/-- Preserving the input flag on each positive output fiber preserves its full event mass. -/
private lemma actual_flag_mass {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H))
    (source : Store pre → Bool) (output : Store post → Bool) (wanted : Bool)
    (preserved : ∀ flag,
      let input := state.selectClassical (fun entry => source entry.1) flag
      let result := code.execute environment Reference input
      ∀ entry, 0 < (result.block entry).mass → output entry.1 = flag) :
    (code.execute environment Reference state).effectWeight
      (fun entry => if output entry.1 = wanted then Effect.one _ else Effect.zero _) =
    state.effectWeight
      (fun entry => if source entry.1 = wanted then Effect.one _ else Effect.zero _) := by
  let read (entry : Store pre × (model.HiddenState × H)) := source entry.1
  let atom (flag : Bool) := code.execute environment Reference (state.selectClassical read flag)
  have each (flag : Bool) :
      (atom flag).effectWeight (fun entry =>
        if output entry.1 = wanted then Effect.one _ else Effect.zero _) =
      if flag = wanted then (state.selectClassical read flag).mass else 0 := by
    have same := gated_weight_supported (atom flag) (fun entry => output entry.1) flag
      wanted (fun _ => Effect.one _) (preserved flag)
    have entire (result : State post Reference (model.HiddenState × (H × code.Path))) :
        result.effectWeight (fun _ => Effect.one _) = result.mass := by
      simp only [ExecutionState.effectWeight, Effect.weight_one, ExecutionState.mass]
    simpa only [entire, atom, Circuit.execute_mass] using same
  have full := Circuit.effectWeight_execute_partition code environment state read
    (fun entry => if output entry.1 = wanted then Effect.one _ else Effect.zero _)
  rw [full]
  change (∑ flag : Bool, (atom flag).effectWeight
    (fun entry => if output entry.1 = wanted then Effect.one _ else Effect.zero _)) = _
  simp only [each, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact selected_mass state read wanted

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
