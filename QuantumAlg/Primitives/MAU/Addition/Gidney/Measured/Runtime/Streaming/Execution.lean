/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Records
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Execution.Word

/-!
# Complete correlated execution of actual runtime streaming

The Kraus products follow the same original native words and physical vents.
Each subsequent word reads the Store returned by its actual predecessor. The
equations retain every selected arm, measurement outcome, overwritten Store
fiber, hidden state and prior history beside an arbitrary external Reference.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming

noncomputable section

open Execution EncodedBit
open scoped BigOperators

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The native words read the real stored offset; vents use their actual physical Kraus operator. -/
def atomKraus (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) :
    (atom : Atom width) → Store ctx → Outcome layout physical sameWires atom →
      HilbertOperator (ctx.register.prod Reference)
  | .compute index, store, _ => UnitaryOperator.prodTensor
      ((native physical sameWires
        (layout.computeCarryGates wide (storedWord source store) index)).matrix environment)
      (1 : UnitaryOperator Reference)
  | .extract index, _, _ => UnitaryOperator.prodTensor
      ((native physical sameWires (layout.extractCarryGates index)).matrix environment)
      (1 : UnitaryOperator Reference)
  | .vent index positive, store, outcome => Instruction.actualKraus physical sameWires output
      environment Reference (selectedInstruction layout wide 0 (.vent index positive)) store outcome
  | .finish index, store, _ => UnitaryOperator.prodTensor
      ((native physical sameWires
        (layout.finishCarryGates wide (storedWord source store) index)).matrix environment)
      (1 : UnitaryOperator Reference)

/-- Chronological products keep the true intermediate Store at every measured stage. -/
def wordKraus (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) :
    (atoms : List (Atom width)) → Store ctx → WordOutcomes layout physical sameWires atoms →
      HilbertOperator (ctx.register.prod Reference)
  | [], _, _ => 1
  | atom :: rest, store, outcomes =>
      let first := atomRecord (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output atom store outcomes.1
      wordKraus layout wide physical sameWires source output environment Reference
          rest first.1 outcomes.2 *
        atomKraus layout wide physical sameWires source output environment Reference
          atom store outcomes.1

/-- The initial actual offset matrix precedes the same complete retained carry instrument. -/
def codeKraus (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : Unit × WordOutcomes layout physical sameWires (word width)) :
    HilbertOperator (ctx.register.prod Reference) :=
  wordKraus (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output environment Reference (word width)
      (offsetRecord (oracles := oracles) (operations := operations) (services := services)
        layout physical sameWires source store).1 outcomes.2 *
    (UnitaryOperator.prodTensor
      ((native physical sameWires (layout.offsetGates (storedWord source store))).matrix
        environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

private lemma native_blocks
    (body : Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (record : Store ctx → Store ctx × body.Path)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (equation : body.execute environment Reference state =
      (state.applyUnitary fun entry =>
        UnitaryOperator.prodTensor (operator entry.1) (1 : UnitaryOperator Reference)).mapClassical
          (fun entry => ((record entry.1).1,
            (entry.2.1, (entry.2.2, (record entry.1).2))))) result :
    ((body.execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ _outcome : Unit,
        if Instrument.retainedRecord (fun store (_ : Unit) => record store)
            original () = result then
          let chosen := UnitaryOperator.prodTensor (operator original.1)
            (1 : UnitaryOperator Reference)
          (chosen : HilbertOperator (ctx.register.prod Reference)) * (state.block original).matrix *
            (chosen : HilbertOperator (ctx.register.prod Reference)).conjTranspose
        else 0 := by
  rw [equation]
  have pushed := ExecutionState.mapClassical_block_matrix
    (state.applyUnitary fun entry =>
      UnitaryOperator.prodTensor (operator entry.1) (1 : UnitaryOperator Reference))
    (fun entry => ((record entry.1).1, (entry.2.1, (entry.2.2, (record entry.1).2)))) result
  refine pushed.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  simp only [Fintype.sum_unique]
  by_cases selected : ((record original.1).1,
      (original.2.1, (original.2.2, (record original.1).2))) = result
  · simp only [Instrument.retainedRecord, ite_eq_left selected,
      ExecutionState.applyUnitary_block, DensityOperator.applyUnitary_matrix]
    exact (ite_eq_left selected).symm
  · simp only [Instrument.retainedRecord, ite_eq_right selected]
    exact (ite_eq_right selected).symm

private lemma instruction_blocks (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (instruction : Instruction encoding (width - 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((instruction.circuit physical sameWires output).execute environment Reference state).block
      result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : instruction.PhysicalOutcome physical sameWires,
          if Instrument.retainedRecord (instruction.actualRecord (oracles := oracles)
              (operations := operations) (services := services) physical sameWires output)
              original outcome = result then
            instruction.actualKraus physical sameWires output environment.quantum Reference
                original.1 outcome * (state.block original).matrix *
              (instruction.actualKraus physical sameWires output environment.quantum Reference
                original.1 outcome).conjTranspose
          else 0 := by
  exact Instruction.instruction_matrix physical sameWires output instruction
    environment state result

/-- Each actual fixed arm or physical vent has its full original/reference block equation. -/
lemma atomCode_blocks (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (atom : Atom width)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((atomCode layout wide physical sameWires source output atom).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : Outcome layout physical sameWires atom,
          if Instrument.retainedRecord (atomRecord (oracles := oracles) (operations := operations)
              (services := services) layout wide physical sameWires source output atom)
              original outcome = result then
            atomKraus layout wide physical sameWires source output environment.quantum Reference
                atom original.1 outcome * (state.block original).matrix *
              (atomKraus layout wide physical sameWires source output environment.quantum Reference
                atom original.1 outcome).conjTranspose
          else 0 := by
  cases atom with
  | compute index =>
      exact native_blocks (computeCode layout wide physical sameWires source index)
        (bitRecord physical sameWires source (carryPosition index)
          (computeGates layout wide index true) (computeGates layout wide index false))
        (fun store => (native physical sameWires
          (layout.computeCarryGates wide (storedWord source store) index)).matrix
            environment.quantum)
        environment Reference state
        (computeCode_execute layout wide physical sameWires source index
          environment Reference state) result
  | finish index =>
      exact native_blocks (finishCode layout wide physical sameWires source index)
        (bitRecord physical sameWires source (carryPosition index)
          (finishGates layout wide index true) (finishGates layout wide index false))
        (fun store => (native physical sameWires
          (layout.finishCarryGates wide (storedWord source store) index)).matrix
            environment.quantum)
        environment Reference state
        (finishCode_execute layout wide physical sameWires source index
          environment Reference state) result
  | extract index =>
      exact instruction_blocks physical sameWires output
        (.native (layout.extractCarryGates index)) environment Reference state result
  | vent index positive =>
      exact instruction_blocks physical sameWires output
        (selectedInstruction layout wide 0 (.vent index positive))
        environment Reference state result

/-- Actual source-position words compose through real returned Stores and full retained paths. -/
lemma wordCode_blocks (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) :
    ∀ (atoms : List (Atom width)) (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)) result,
    (((wordCode layout wide physical sameWires source output atoms).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : WordOutcomes layout physical sameWires atoms,
          if Instrument.retainedRecord (wordRecord (oracles := oracles) (operations := operations)
              (services := services) layout wide physical sameWires source output atoms)
              original outcomes = result then
            wordKraus (oracles := oracles) (operations := operations) (services := services)
                layout wide physical sameWires source output environment.quantum Reference
                atoms original.1 outcomes * (state.block original).matrix *
              (wordKraus (oracles := oracles) (operations := operations) (services := services)
                layout wide physical sameWires source output environment.quantum Reference
                atoms original.1 outcomes).conjTranspose
          else 0 := by
  intro atoms
  induction atoms with
  | nil =>
      intro Reference History _ state result
      exact Instruction.wordCircuit_block_matrix physical sameWires output environment []
        Reference state result
  | cons atom rest ih =>
      intro Reference History _ state result
      have actual := Instrument.execute_sequenceRetainedBlocks
        (atomCode layout wide physical sameWires source output atom)
        (wordCode layout wide physical sameWires source output rest)
        (atomRecord layout wide physical sameWires source output atom)
        (wordRecord layout wide physical sameWires source output rest)
        (fun reference store outcome => atomKraus layout wide physical sameWires source output
          environment.quantum reference atom store outcome)
        (fun reference store outcomes => wordKraus layout wide physical sameWires source output
          environment.quantum reference rest store outcomes)
        environment
        (fun reference _ _ input selected => atomCode_blocks layout wide physical sameWires source
          output atom environment reference input selected)
        (fun reference _ _ input selected => ih reference input selected)
        Reference state result
      refine actual.trans ?_
      apply Finset.sum_congr rfl
      intro original _
      simp only [WordOutcomes, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      rfl

/-- The complete actual streaming prefix obeys the same full correlated instrument equation. -/
lemma code_blocks (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((code layout wide physical sameWires source output).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : Unit × WordOutcomes layout physical sameWires (word width),
          if Instrument.retainedRecord (codeRecord (oracles := oracles) (operations := operations)
              (services := services) layout wide physical sameWires source output)
              original outcomes = result then
            codeKraus (oracles := oracles) (operations := operations) (services := services)
                layout wide physical sameWires source output environment.quantum Reference
                original.1 outcomes * (state.block original).matrix *
              (codeKraus (oracles := oracles) (operations := operations) (services := services)
                layout wide physical sameWires source output environment.quantum Reference
                original.1 outcomes).conjTranspose
          else 0 := by
  have actual := Instrument.execute_sequenceRetainedBlocks
    (offsetCode layout physical sameWires source)
    (wordCode layout wide physical sameWires source output (word width))
    (fun store (_ : Unit) => offsetRecord layout physical sameWires source store)
    (wordRecord layout wide physical sameWires source output (word width))
    (fun reference store (_ : Unit) => UnitaryOperator.prodTensor
      ((native physical sameWires (layout.offsetGates (storedWord source store))).matrix
        environment.quantum) (1 : UnitaryOperator reference))
    (fun reference store outcomes => wordKraus layout wide physical sameWires source output
      environment.quantum reference (word width) store outcomes)
    environment
    (fun reference _ _ input selected => native_blocks
      (offsetCode layout physical sameWires source)
      (offsetRecord layout physical sameWires source)
      (fun store =>
        (native physical sameWires (layout.offsetGates (storedWord source store))).matrix
          environment.quantum)
      environment reference input
      (offsetCode_execute layout physical sameWires source environment reference input) selected)
    (fun reference _ _ input selected => wordCode_blocks layout wide physical sameWires source
      output environment (word width) reference input selected)
    Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming
