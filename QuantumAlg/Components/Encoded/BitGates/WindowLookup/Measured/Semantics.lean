/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Tree.Mask

/-!
# Exact instrument of the actual parallel word measurement and reset

All H gates precede the actual chronological MZ writes. The paid native
packing instruction reads those real finite cells; its actual final Store
selects the X layer on those same physical result systems. Complete incoming
Store/history fibers and arbitrary external reference blocks remain explicit.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat}

/-- The actual reset returns its Store and full fixed outcome path. -/
def measuredWordStep (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) :
    Store ctx × (measuredResetWordCircuit (oracles := oracles) (services := services)
      physical sameWires target distinct output mask).Path :=
  let measured := Circuit.writeMeasurementPath (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires target output) store path
  let packed := MaskParity.instructionStep (oracles := oracles) (services := services)
    (resultPackOp output mask) measured
  (packed.1, ((), (path, (packed.2, resultGroupedPath physical sameWires target output distinct
    oracles services packed.1))))

/-- The real record retains the measured outcome, paid packed value
and each fixed correction path. -/
def measuredWordRecord (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    {History : Type} (entry : Store ctx × (services.HiddenState × History))
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) :
    Store ctx × (services.HiddenState × (History ×
      (measuredResetWordCircuit (oracles := oracles) (services := services)
        physical sameWires target distinct output mask).Path)) :=
  let result := measuredWordStep (oracles := oracles) (services := services)
    physical sameWires target distinct output mask entry.1 path
  (result.1, (entry.2.1, (entry.2.2, result.2)))

private lemma groupedCorrection_apply (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (resultGroupedCorrection physical sameWires target output oracles distinct services).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (resultGroupedOperator physical sameWires target output distinct environment.quantum
          entry.1) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          resultGroupedPath physical sameWires target output distinct oracles
            services entry.1)))) :=
  resultGroupedCorrection_execute physical sameWires target output distinct services environment
    Reference state

/-- The actual word instrument keeps the real pack and outcome reads in each Store. -/
lemma measuredResetWordCircuit_execute (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (measuredResetWordCircuit physical sameWires target distinct output mask).execute
        environment Reference state =
      ((ExecutionState.measureZ
        (state.applyUnitary fun _ => UnitaryOperator.prodTensor
          ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
            (wordHadamardProgram physical oracles target distinct)).matrix environment.quantum)
          (1 : UnitaryOperator Reference))
        (fun basis : (Register.prod ctx.register Reference).Index =>
          Circuit.measurementBasisPath (gates := AlgorithmGate.model) (oracles := oracles)
            (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
            (resultReadouts physical sameWires target output) basis.1)).applyUnitary
          fun entry => UnitaryOperator.prodTensor
            ((measuredWordCorrection (services := services) physical sameWires target distinct
              output mask entry.1.1 entry.2).matrix environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              measuredWordRecord physical sameWires target distinct output mask
                entry.1 entry.2) := by
  unfold measuredResetWordCircuit measuredResetWordGrouped
  rw [Circuit.execute_seq, Circuit.execute_unitary, Circuit.execute_seq,
    Circuit.measurementSequence_execute_joint, Circuit.execute_seq, resultPack_execute,
    groupedCorrection_apply]
  simp only [State.mapHistory, ExecutionState.mapClassical_measureZ,
    ExecutionState.applyUnitary_mapClassical, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  simp only [MaskParity.instructionStep, resultGroupedOperator_eq_packed, measuredWordCorrection,
    measuredWordFinalStore]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.EncodedBit.WindowLookup
