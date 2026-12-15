/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Envelope
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout.Counts

/-! # Native labels of the actual complete direct-readout word -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
namespace ResultFrame
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask
variable {ctx : RuntimeCtx .quantum} {width : Nat} {Data : Type}
  {encoding : BinaryLabelEncoding Data} {services : ClassicalOracleModel}

/-- The direct path pays every original H, physical measurement, nominal pack, and selected X. -/
lemma directReset_pool_le (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (path : (frame.directReset (oracles := .empty) (services := services)
      owned physical same word distinct).Path) :
    (frame.directReset (oracles := .empty) (services := services)
      owned physical same word distinct).resourcePool path ≤ measuredResetWordEnvelope
        services width := by
  dsimp only [directReset, Circuit.Path] at path
  have first := AlgorithmGate.algorithmGate_unitaryCircuit_pool_le (ctx := ctx) (allocate := false)
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
      (wordHadamardProgram physical .empty word distinct)) BitWord.model services width 0 0
    (by
      intro coordinate
      rw [unitaryOfEqualWires_cost, wordHadamard_gate_count]
      cases coordinate <;> simp) path.1
  have measured := Circuit.measurementSequence_qubit_resourcePool
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical same word frame.output) (by
      intro item member
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
      exact resultWire_qubit physical same (word.bit index)) path.2.1
  simp only [resultReadouts, List.length_ofFn] at measured
  have last : (frame.correction owned .empty BitWord.model services).resourcePool path.2.2.2 ≤
      AlgorithmGate.gateEnvelope BitWord.model services width 0 0 := by
    obtain ⟨selected, bounded, pool⟩ := frame.correction_resourcePool
      owned .empty BitWord.model services path.2.2.2
    rw [pool]
    apply ResourcePool.le_iff_count.mpr
    intro coordinate
    rw [ResourcePool.count_nsmul, ResourcePool.count_singleton]
    by_cases equal : Resource.Event.gate
        (model := .quantum AlgorithmGate.model .empty BitWord.model services)
        .singleQubit = coordinate
    · subst coordinate
      simpa only [ite_true, Nat.mul_one,
        AlgorithmGate.count_gateEnvelope] using bounded
    · simp [equal]
  change ResourcePool.ofList (_ ++ (_ ++ (_ ++ _))) ≤ _
  simp only [ResourcePool.ofList_append]
  exact add_le_add first (add_le_add measured.le (add_le_add le_rfl last))

end
end ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
