/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.Validity
import all QuantumAlg.Components.Classical.EllipticCurve.Input.References
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Supported
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Core.Algorithm.AlgorithmRun.PositivePath

/-! # The complete preparation ledger on positive paths above the scan cutoff -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity : Nat}

/-- Only the small scan is absent. The cutoff, fresh offset and both table families remain. -/
def largeEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width capacity baseCount : Nat) : ResourcePool model :=
  Cutoff.envelope model capacity +
    OffsetPoint.Runtime.Preparation.envelope model width capacity baseCount

/-- No assumption on the externally held reference or on the accumulated history is needed. -/
lemma large_pool_le {environment : model.Environment} {Reference : Register}
    {History : Type} [Fintype History] (baseCount : Nat)
    (witness : Input.Witness width capacity)
    (input : CInputRef ctx (Input.shape width capacity))
    (state : State ctx Reference (model.HiddenState × History))
    (valid : ∀ source, 0 < (state.block source).mass → Input.valid witness (source.1.read input))
    (large : cutoff capacity < witness.instanceData.subgroupOrder)
    {path : (code (model := model) baseCount input).Path}
    (positive : (code baseCount input).PositivePath environment state path) :
    (code (model := model) baseCount input).resourcePool path ≤
      largeEnvelope model width capacity baseCount := by
  let decision := Prefix.code (model := model) input
  let branch := selected (model := model) baseCount (Prefix.liftInput capacity input)
    (Cutoff.flagRead (Prefix.flagRef ctx capacity))
  have order : ∀ source, 0 < (state.block source).mass →
      cutoff capacity < (source.1.read (Input.orderRef input)).toNat := by
    intro source active
    rw [Input.read_orderRef, Input.valid_order witness (valid source active)]
    exact large
  have first : decision.resourcePool path.1 ≤ Cutoff.envelope model capacity := by
    obtain ⟨returned, active, equal⟩ := positive.first decision branch
    exact equal ▸ Prefix.large_supported_pool_le environment witness input state order
      returned active
  exact WindowTables.Accounting.seq_pool_le decision branch _ _ path first
    (selected_pool_le baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)) path.2)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
