/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Control
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction
import all QuantumAlg.Components.Gates.OpenControl.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement

/-! # The fixed native word for a chosen original binary gap

The original left and right exponents specify physical positions. The
paid flags choose the actual active and first-gap arms. The controlled
Hadamards keep the same control, target range, and chronological ordering.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {degree capacity : Nat} {oracles : OracleModel}
    {operations : ClassicalOpModel}

/-- One original open-control Hadamard at its two fixed physical positions. -/
private def openHadamard (control target : Fin ctx.systemCount) (different : control ≠ target)
    (controlQubit : (ctx.quantumLayout.wire control).dimension = 2)
    (targetQubit : (ctx.quantumLayout.wire target).dimension = 2) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  UnitaryCircuit.placeAt Gate.OpenControl.layout ctx.quantumLayout
    { toFun := ![control, target]
      inj' := by
        intro left right same
        fin_cases left <;> fin_cases right <;> simp_all }
    (by
      intro port
      fin_cases port
      · exact controlQubit.symm
      · exact targetQubit.symm)
    (Gate.OpenControl.hadamard oracles)

/-- Ascending gap offsets control the same chronological native Hadamard words. -/
def gapHadamards (position : Fin degree ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (lower upper : Fin degree) (ordered : lower < upper) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  .indexedProduct "sv24-runtime-gap-hadamards" (upper.val - lower.val)
    (.identity AlgorithmGate.model oracles ctx.quantumLayout) fun offset => by
      let index : Fin degree := ⟨lower.val + offset.val, by
        have below := offset.isLt
        omega⟩
      have indexLt : index < upper := by
        have below := offset.isLt
        change lower.val + offset.val < upper.val
        omega
      exact openHadamard (position upper) (position index)
        (fun same => (ne_of_lt indexLt) (position.injective same).symm)
        (qubit upper) (qubit index)

/-- Read the true active and first-gap selectors around the original fixed word. -/
def gapCode (active first : CInputRef ctx .bit)
    (full openControlled : Circuit
      (.quantum (AlgorithmGate.Ratio.model 1 capacity) oracles operations) ctx ctx false)
    (hadamards : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 capacity) oracles operations) ctx ctx false :=
  .ifBit active
    ((Circuit.ifBit first full openControlled).seq
      (.unitary (AlgorithmGate.Ratio.includeWord hadamards)))
    (Circuit.id (model := .quantum (AlgorithmGate.Ratio.model 1 capacity) oracles operations)
      (allowAllocation := false) ctx)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
