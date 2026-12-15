/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.BankReset
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.SuffixResources

/-! # Original native budgets for a measured RSA round -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Round

noncomputable section

open Execution

/-- The original source widths determine the single paid packing leaf. -/
def packingBudget (m ell : Nat) : ResourcePool model :=
  ResourcePool.singleton (.classicalOperation
    (BitWord.selectedCoordinate (execution := model)
      (.nominalEncoding (.packFiniteBits (resultBits m ell)))))

/-- Independent full-round envelope includes every original member, pack, reset and loader event. -/
def eventBudget (m ell width N : Nat) : ResourcePool model :=
  Resources.memberBudget m ell width + packingBudget m ell +
    (BankReset.eventBudget width + EncodedBit.Word.BasisLoad.xCount (seedLabel width N) •
      ResourcePool.singleton (model := model) (.gate .singleQubit))

/-- Full-round quantum time includes the true correction layer and the native seed loader. -/
def quantumTimeLimit (m ell width N : Nat) : Nat :=
  Resources.memberTime m ell width + (1 + EncodedBit.Word.BasisLoad.xCount (seedLabel width N))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (m ell width : Nat)

/-- The actual single paid packing instruction contributes its declaration-owned coordinate. -/
lemma measuredRound_packing_events
    (result : CWriteRef (context base noQuantum m ell width) (.bits (resultBits m ell)))
    (path : (Packing.code base noQuantum m ell width result).Path) :
    (Packing.code base noQuantum m ell width result).resourcePool path = packingBudget m ell := by
  change ResourcePool.ofList
    ((Packing.code base noQuantum m ell width result).eventTrace path) = _
  rw [Packing.measuredPacking_eventTrace]
  rfl

/-- Full reset and literal reload contribute their own actual native paths. -/
lemma measuredRound_restart_events (modulus : BitVec width)
    (path : (Reload.resetReload base noQuantum m ell width modulus.toNat).Path) :
    (Reload.resetReload base noQuantum m ell width modulus.toNat).resourcePool path ≤
      BankReset.eventBudget width +
        EncodedBit.Word.BasisLoad.xCount (seedLabel width modulus.toNat) •
          ResourcePool.singleton (model := model) (.gate .singleQubit) := by
  have reset := BankReset.measuredBankReset_events base noQuantum m ell width path.1
  have reload := Reload.measuredReload_events base noQuantum m ell width modulus.toNat path.2
  simpa only [Reload.resetReload, Circuit.resourcePool, Circuit.eventTrace,
    ResourcePool.ofList_append, reload] using add_le_add reset reload.le

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Round
