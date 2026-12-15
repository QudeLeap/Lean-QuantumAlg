/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Readout
import all QuantumAlg.Core.Execution.Composition.PathProjection
import all QuantumAlg.Core.Execution.State.History

/-! # Reuse every original observation that forgets the internal execution path -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {extra lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

attribute [local irreducible] Circuit.execute Circuit.pathFintype

lemma projected (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Model (services := services)).Environment) (reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx reference (services.HiddenState × History))
    (onto : Function.Surjective encoding.encode) :
    Circuit.executeForgettingPath environment reference
      (query p bank wires roles different results separate body) state =
    Circuit.executeForgettingPath environment reference
      (scopedCircuit p bank wires roles different results separate body) state := by
  let original := originalScopedReadoutExecution p bank wires roles different results
    separate body environment reference state onto
  refine Eq.trans (Circuit.executeForgettingPath_of_recorded environment reference _ state
    (outcome (services := services) p bank wires roles different results separate body)
    original ?_) (Circuit.executeForgettingPath_of_recorded environment reference _ state
      (scopedMeasurementPath (services := services) p bank wires roles different results
        separate body) original ?_).symm
  · unfold State.mapHistory
    refine Eq.trans ?_ (readout_eq_original p bank wires roles different results separate body
      environment reference state onto)
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · unfold State.mapHistory
    refine Eq.trans ?_ (scoped_readout_eq_original_execution p bank wires roles different
      results separate body environment reference state onto)
    exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
