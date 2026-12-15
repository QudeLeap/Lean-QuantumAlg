/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Core.Execution.Measurement.Sequence.Matrix

/-!
# Complete actual instrument of the directly controlled measured reset

Every full original Store/history block undergoes the real H/MZ prefix and
paid mask write. Its unchanged real finite outcome cells control the fixed
parallel X layer. The exact equation keeps arbitrary external reference
correlations, subnormalized mass and the entire native correction path.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- The full actual reset preserves complete records and applies the measured direct mask. -/
lemma directReset_execute (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (frame.directReset owned physical sameWires word distinct).execute
        environment Reference state =
      ((ExecutionState.measureZ
        (state.applyUnitary fun _ => UnitaryOperator.prodTensor
          ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
            (wordHadamardProgram physical oracles word distinct)).matrix environment.quantum)
          (1 : UnitaryOperator Reference))
        (fun basis : (Register.prod ctx.register Reference).Index =>
          Circuit.measurementBasisPath (gates := AlgorithmGate.model) (oracles := oracles)
            (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
            (resultReadouts physical sameWires word frame.output) basis.1)).applyUnitary
          fun entry => UnitaryOperator.prodTensor
            (frame.directWordCorrection (services := services) owned physical sameWires word
              entry.1.1 entry.2 environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              frame.directWordRecord owned physical sameWires word distinct entry.1 entry.2) := by
  unfold directReset
  rw [Circuit.execute_seq, Circuit.execute_unitary, Circuit.execute_seq,
    Circuit.measurementSequence_execute_joint, Circuit.execute_seq, resultPack_execute,
    correction_execute]
  simp only [State.mapHistory, ExecutionState.mapClassical_measureZ,
    ExecutionState.applyUnitary_mapClassical, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  refine (ExecutionState.executionState_mapClassical_comp_instances
    (result := Classical.decEq _) _ _ _).trans ?_
  refine (ExecutionState.executionState_mapClassical_comp_instances
    (result := Classical.decEq _) _ _ _).trans ?_
  dsimp only [Function.comp_def, directWordCorrection, directWordRecord,
    measuredWordFinalStore, Circuit.measurementRecord, MaskParity.instructionStep]
  exact ExecutionState.executionState_mapClassical_congr
    (C := (Store ctx × (services.HiddenState × History)) ×
      (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
        (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
        (resultReadouts physical sameWires word frame.output)).Path)
    (D := Store ctx × (services.HiddenState × (History ×
      (frame.directReset (oracles := oracles) (services := services)
        owned physical sameWires word distinct).Path))) _ rfl

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
