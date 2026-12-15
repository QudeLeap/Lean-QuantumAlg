/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Selected.Bit
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Fixed native arms controlled by bits of an existing classical word

The source word is a structural read of actual storage. Its little-endian
arithmetic positions are converted to the nominal word's most-significant-bit
positions. Each comparison stores two concrete native words and retains the
complete Store, selected path, hidden state and external Reference.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The complete finite word encoded in the actual source cell. -/
def storedWord (source : CInputRef ctx (.unsignedWord width)) (store : Store ctx) :
    BitVec width :=
  match store.read source with
  | .unsignedWord value => BitVec.ofFin value

/-- Read the original arithmetic bit through the nominal word's opposite indexing convention. -/
def bitInput (source : CInputRef ctx (.unsignedWord width)) (index : Fin width) :
    CInputRef ctx .bit :=
  .wordBitGet source index.rev

/-- Every arithmetic position observes precisely its original little-endian stored bit. -/
lemma bitInput_read (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (store : Store ctx) :
    (store.read (bitInput source index)).toBool = (storedWord source store).getLsbD index.val := by
  change ((store.read source).wordBitGet index.rev).toBool = _
  cases actual : store.read source with
  | unsignedWord value =>
      simp only [storedWord, actual, CShape.Value.wordBitGet, CShape.Value.toBool,
        BitVec.getLsbD_ofFin, Fin.val_rev]
      congr 1
      have bounded := index.isLt
      omega

/-- A concrete native source word is placed on exactly the same complete physical wires. -/
def native (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (GateSpec.programList physical oracles gates)

/-- One actual source bit selects two stored native words, without allocating a copy or qubit. -/
def bitChoice (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  .ifBit (bitInput source index)
    (.unitary (native physical sameWires whenTrue))
    (.unitary (native physical sameWires whenFalse))

/-- The comparison records the actual selected arm and preserves all original classical cells. -/
def bitRecord (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) (store : Store ctx) :
    Store ctx × (bitChoice (oracles := oracles) (operations := operations)
      (services := services) physical sameWires source index whenTrue whenFalse).Path :=
  (store, if (store.read (bitInput source index)).toBool then Sum.inl () else Sum.inr ())

/-- The native operator uses the original stored arithmetic bit, including its complete phase. -/
def bitOperator (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) (environment : oracles.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  (native physical sameWires
    (if (storedWord source store).getLsbD index.val then whenTrue else whenFalse)).matrix
      environment

/-- Every full input block retains its actual record and arbitrary reference correlations. -/
lemma bitChoice_execute (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (bitChoice physical sameWires source index whenTrue whenFalse).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (bitOperator physical sameWires source index whenTrue whenFalse environment.quantum
          entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := bitRecord physical sameWires source index whenTrue whenFalse entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have executed := Circuit.ifBitUnitary_execute (allowAllocation := false)
    (bitInput source index) (native physical sameWires whenTrue)
    (native physical sameWires whenFalse) environment state
  have chosen (store : Store ctx) :
      (if (store.read (bitInput source index)).toBool then native physical sameWires whenTrue
        else native physical sameWires whenFalse) =
      native (oracles := oracles) physical sameWires
        (if (storedWord source store).getLsbD index.val then whenTrue else whenFalse) := by
    rw [bitInput_read]
    cases (storedWord source store).getLsbD index.val <;> rfl
  simp only [chosen] at executed
  refine executed.trans ?_
  exact ExecutionState.executionState_mapClassical_congr_decision
    _ _ _ (fun _ => rfl) _ _

/-- Both concrete arms, their placement nodes and the actual comparison contribute to size. -/
lemma bitChoice_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    (bitChoice (oracles := oracles) (operations := operations) (services := services)
      physical sameWires source index whenTrue whenFalse).size =
        2 * (whenTrue.length + whenFalse.length) + 7 := by
  change 1 + (1 + (1 + (GateSpec.programList physical oracles whenTrue).size)) +
    (1 + (1 + (GateSpec.programList physical oracles whenFalse).size)) = _
  rw [GateSpec.gateSpec_programList_size, GateSpec.gateSpec_programList_size]
  omega

/-- The actual selected path emits exactly the selected original native word's events. -/
lemma bitChoice_trace (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) (store : Store ctx) :
    (bitChoice (oracles := oracles) (operations := operations) (services := services)
      physical sameWires source index whenTrue whenFalse).eventTrace
        (bitRecord physical sameWires source index whenTrue whenFalse store).2 =
      (GateSpec.programList physical oracles
        (if (storedWord source store).getLsbD index.val then whenTrue else whenFalse)).eventTrace
          operations services := by
  unfold bitRecord
  rw [bitInput_read]
  cases (storedWord source store).getLsbD index.val <;> rfl

/-- The real chosen native dependency expression retains its exact gate scheduling. -/
lemma bitChoice_depth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) (store : Store ctx) :
    (bitChoice (oracles := oracles) (operations := operations) (services := services)
      physical sameWires source index whenTrue whenFalse).eventDepth
        (bitRecord physical sameWires source index whenTrue whenFalse store).2 =
      (GateSpec.programList physical oracles
        (if (storedWord source store).getLsbD index.val then whenTrue else whenFalse)).eventDepth
          operations services := by
  unfold bitRecord
  rw [bitInput_read]
  cases (storedWord source store).getLsbD index.val <;> rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
