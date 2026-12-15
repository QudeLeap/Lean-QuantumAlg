/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.Input.Program.Resources.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.FixedFuel.Reset.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.FixedFuel.Resources.Support
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Gram.Program.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.NearestPlane.Program.Resources.Support
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Row.Movement
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Support
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Literal native bounds of the actual fixed-fuel LLL and nearest-plane suffixes -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (oracles : OracleModel)

/-- The exact selected word-and-bit coordinates granted by the shared signed pool. -/
def literalSignedAlphabet (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.ofList
    [.classicalOperation (.bit .copy),
      .classicalOperation (.bit .xor),
      .classicalOperation (.bit .not),
      .classicalOperation (.wordUnary .copy width),
      .classicalOperation (.wordUnary .complement width),
      .classicalOperation (.wordUnary .increment width),
      .classicalOperation (.wordUnary .shiftLeft width),
      .classicalOperation (.wordBinary .mulLow width),
      .classicalOperation (.wordBinary .sub width),
      .classicalOperation (.wordBinary .add width),
      .classicalOperation (.wordBinary .lessThan width),
      .classicalOperation (.wordUnary .shiftLeft (width + 1)),
      .classicalOperation (.wordUnary .decrement (width + 1)),
      .classicalOperation (.wordBinary .add (width + 1)),
      .classicalOperation (.wordResize width (width + 1)),
      .classicalOperation (.wordResize (width + 1) width),
      .classicalOperation (.divRem (width + 1) (width + 1))]

private lemma signedAlphabet_eq (width : Nat) :
    ClassicalRoutines.NumberTheory.SignedWord.nativeAlphabet
      (model := recoveryLiteralModel oracles) width =
      literalSignedAlphabet oracles width := rfl

private lemma flattenRepeat_pool {execution : ExecutionModel} (count : Nat)
    (events : List (Resource.Event execution)) :
    ResourcePool.ofList (List.replicate count events).flatten =
      ResourcePool.scale count (ResourcePool.ofList events) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [List.replicate_succ, List.flatten_cons, ResourcePool.ofList_append, ih,
        ResourcePool.scale_succ]

/-- Preserve the six Gram products, both latch clears and the same fixed-fuel pool. -/
lemma initializedLll_eq_literal (fuel width : Nat) :
    let execution := recoveryLiteralModel oracles
    LatticeWideLllMachine.initializedEventEnvelope (model := execution) fuel width =
      (ResourcePool.scale 6 (ResourcePool.ofList (model := execution)
        [.classicalOperation (.wordBinary .mulLow width),
          .classicalOperation (.wordBinary .mulLow width),
          .classicalOperation (.wordBinary .add width),
          .classicalOperation (.wordBinary .mulLow width),
          .classicalOperation (.wordBinary .add width)]) +
        ResourcePool.ofList (model := execution)
          [.classicalOperation (.bit .xor), .classicalOperation (.bit .xor)]) +
      ResourcePool.scale (130 * fuel) (literalSignedAlphabet oracles width) := by
  dsimp only
  rw [LatticeWideLllMachine.initializedEventEnvelope_eq (model := recoveryLiteralModel oracles)]
  unfold LatticeFixedFuelMachine.refreshResetTrace LatticeMetricMachine.gramTrace
    LatticeFixedFuelMachine.fixedFuelEventEnvelope
  rw [ResourcePool.ofList_append, flattenRepeat_pool, signedAlphabet_eq]
  all_goals rfl

/-- The actual saved-target copy and nearest-plane budget retain the same 128-fold bound. -/
lemma nearestPlaneTail_eq_literal (width : Nat) :
    let execution := recoveryLiteralModel oracles
    ResourcePool.ofList (LatticeRows.pointCopyTrace (model := execution) width) +
        LatticeNearestPlaneThree.eventEnvelope (model := execution) width =
      ResourcePool.scale 3 (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordUnary .copy width))) +
        ResourcePool.scale 128 (literalSignedAlphabet oracles width) := by
  dsimp only
  unfold LatticeRows.pointCopyTrace LatticeNearestPlaneThree.eventEnvelope
  rw [ResourcePool.ofList_replicate, signedAlphabet_eq]
  all_goals rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
