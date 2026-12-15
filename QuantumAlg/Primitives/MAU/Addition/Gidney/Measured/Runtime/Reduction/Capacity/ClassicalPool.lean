/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Resources
import all
  QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.ClassicalPool

/-! # Exact classical coordinates of the full-capacity recorded modular row -/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity

noncomputable section

open Execution ClassicalWorkspace EncodedBit Instruction ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- The strict arm also pays the actual resize of the borrowed extended modulus. -/
def capacityClassicalBudget (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  ResourcePool.singleton (.classicalOperation
    (BitWord.selectedCoordinate (.wordResize (width + 1) width))) +
      Reduction.codeClassicalBudget width

private lemma strict_classicalLedger_le (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := strictProgram layout wide physical sameWires modulus offset
    let chosen := strictActual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      Reduction.classicalLedger
        (code.eventTrace (chosen.2.2.record original outcome).2) ≤
        capacityClassicalBudget width := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome,
        Reduction.classicalLedger (code.eventTrace (chosen.2.2.record original outcome).2) ≤
          capacityClassicalBudget width
  unfold strictProgram strictActual recordedWithCells withCellsWithQuantumWires
  apply Scope.recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    let copied := original.1.applyOp (copyLowOp (transport.liftInput modulus) cells.head.ref)
    let row := Scope.actual layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) environment
    let : Fintype row.1 := row.2.1
    have counted := Scope.actual_classicalLedger_le layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)
      environment (copied, original.2) outcome.2
    let emitted := Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model
      services) (allowAllocation := false) (copyLowOp (transport.liftInput modulus) cells.head.ref)
    let copy := Native.step (model := .quantum AlgorithmGate.model oracles BitWord.model
      services) (allowAllocation := false) (copyLowOp (transport.liftInput modulus) cells.head.ref)
      original.1
    change Reduction.classicalLedger (emitted.eventTrace copy.2 ++
      (Scope.program layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)).eventTrace
        (row.2.2.record (copied, original.2) outcome.2).2) ≤ capacityClassicalBudget width
    rw [Reduction.classicalLedger_append, Native.leaf_eventTrace]
    exact add_le_add le_rfl counted

/-- Every actual full-domain record is bounded at its real opcode and operand widths. -/
lemma capacity_actual_classicalLedger_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := program physical sameWires layout modulus offset
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      Reduction.classicalLedger
        (code.eventTrace (chosen.2.2.record original outcome).2) ≤
        capacityClassicalBudget width := by
  dsimp only
  cases width with
  | zero => intros; exact zero_le
  | succ width =>
      cases width with
      | zero =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro original outcome
          cases outcome with
          | inl outcome =>
              have zero := capacity_dyadic_classical layout (by decide) physical sameWires
                offset environment original outcome
              have empty := Reduction.classicalLedger_zero _ zero
              have nonnegative :
                  (0 : ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services))
                    ≤ capacityClassicalBudget 1 := zero_le
              simpa only [program, selectedRecord, Circuit.eventTrace, empty] using nonnegative
          | inr outcome => exact zero_le
      | succ width =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro original outcome
          cases outcome with
          | inl outcome =>
              have zero := capacity_dyadic_classical layout (by omega) physical sameWires
                offset environment original outcome
              have empty := Reduction.classicalLedger_zero _ zero
              have nonnegative :
                  (0 : ResourcePool (.quantum AlgorithmGate.model oracles BitWord.model services))
                    ≤ capacityClassicalBudget (width + 1 + 1) := zero_le
              simpa only [program, selectedRecord, Circuit.eventTrace, empty] using nonnegative
          | inr outcome =>
              have bounded := strict_classicalLedger_le layout (by omega) physical
                sameWires modulus offset environment original outcome
              simp only [program, selectedRecord, Circuit.eventTrace]
              split_ifs with one
              · omega
              · exact bounded

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity
