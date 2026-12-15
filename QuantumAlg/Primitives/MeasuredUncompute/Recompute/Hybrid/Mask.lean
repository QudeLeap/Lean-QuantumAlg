/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled
import all QuantumAlg.Core.Execution.Trace

/-!
# Complete stored-mask feedback with caller-supplied scratch

Every public word position stores its original fixed native Z or controlled-Z
arm before the actual mask bit is copied. Both charged scratch clears and all
copy outputs remain in the complete path. Negative coherent control uses one
X before the whole mask schedule and one X afterwards. The complete ambient
encoding, arbitrary external Reference and original chronological History are
retained for either allocation index; no high mask bit is assumed to vanish.
-/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask

noncomputable section

open QuantumAlg Execution EncodedBit

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (word : EncodedBit.Word encoding width)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- The same original fixed Z arms read the full actual mask through paid copies. -/
def phaseCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredBits.code (allowAllocation := allowAllocation)
    (StoredPhase.native physical sameWires word) (StoredPhase.inputs mask) scratch

/-- Keep both clear outputs, every copy output, every chosen arm and the actual next Store. -/
def phaseRecord (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (phaseCode (services := services) physical sameWires word mask scratch
      (allowAllocation := allowAllocation)).Path :=
  StoredBits.record (allowAllocation := allowAllocation)
    (StoredPhase.native physical sameWires word) (StoredPhase.inputs mask) scratch store

/-- The original complete-mask phase is a mathematical interpretation of fixed syntax. -/
def phaseOperator (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (StoredPhase.nativeAt physical sameWires
    (Word.PhaseCorrection.program physical .empty word
      (fun index => ((store.read mask).bitGet index).toBool))).matrix environment

/-- The mathematical interpretation is exactly the original full physical phase matrix. -/
lemma phaseOperator_matrix (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    phaseOperator physical sameWires word mask environment store =
      (StoredPhase.nativeAt physical sameWires
        (Word.PhaseCorrection.program physical .empty word
          (fun index => ((store.read mask).bitGet index).toBool))).matrix environment := rfl

private lemma phaseSelected_matrix (store : Store ctx)
    (separate : scratch.key ∉ mask.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.selected (StoredPhase.native physical sameWires word)
      (StoredPhase.inputs mask) scratch store).matrix environment =
        phaseOperator physical sameWires word mask environment store := by
  rw [StoredBits.selected_original _ _ _ _ (fun _ => separate)]
  exact StoredPhase.originalSelected_matrix physical sameWires word mask
    (List.finRange width) store environment

/-- Every actual joint CQ block keeps its original mask, Hidden state, History and Reference. -/
lemma phaseCode_execute (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (phaseCode physical sameWires word mask scratch
      (allowAllocation := allowAllocation)).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (phaseOperator physical sameWires word mask environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := phaseRecord physical sameWires word mask scratch entry.1
            (allowAllocation := allowAllocation)
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  change (StoredBits.code (allowAllocation := allowAllocation)
    (StoredPhase.native physical sameWires word) (StoredPhase.inputs mask) scratch).execute
      environment Reference state = _
  rw [StoredBits.code_execute (allowAllocation := allowAllocation)]
  simp_rw [phaseSelected_matrix physical sameWires word mask scratch _ separate
    environment.quantum]
  rfl

/-- Every structural caller read outside scratch survives the real full-mask record. -/
lemma phaseRecord_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    (phaseRecord (services := services) physical sameWires word mask scratch store
      (allowAllocation := allowAllocation)).1.read observed = store.read observed :=
  StoredBits.record_other (allowAllocation := allowAllocation)
    (StoredPhase.native physical sameWires word) (StoredPhase.inputs mask) scratch store
      observed separate

/-- The complete original mask, including every high bit, survives the paid feedback. -/
lemma phaseRecord_mask (store : Store ctx) (separate : scratch.key ∉ mask.storageKeys)
    (allowAllocation : Bool := true) :
    (phaseRecord (services := services) physical sameWires word mask scratch store
      (allowAllocation := allowAllocation)).1.read mask = store.read mask :=
  phaseRecord_other physical sameWires word mask scratch store mask separate
    (allowAllocation := allowAllocation)

/-- The actual final self-XOR clears the supplied scratch for either allocation index. -/
lemma phaseRecord_scratch_zero (store : Store ctx) (allowAllocation : Bool := true) :
    ((phaseRecord (services := services) physical sameWires word mask scratch store
      (allowAllocation := allowAllocation)).1.read (.storage scratch.toCStorageRef)).toBool =
        false :=
  StoredBits.record_scratch_zero (allowAllocation := allowAllocation)
    (StoredPhase.native physical sameWires word) (StoredPhase.inputs mask) scratch store

/-- Every full path retains both actual clear events and the complete intervening schedule. -/
lemma phaseCode_eventTrace {allowAllocation : Bool}
    (path : (phaseCode (services := services) physical sameWires word mask scratch
      (allowAllocation := allowAllocation)).Path) :
    (phaseCode physical sameWires word mask scratch
      (allowAllocation := allowAllocation)).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate
        (execution := StoredBits.model services) (StoredBits.clearOp scratch).label)] ++
      ((StoredBits.loadCode (allowAllocation := allowAllocation)
        (StoredPhase.native physical sameWires word) (StoredPhase.inputs mask) scratch
          (List.finRange width)).eventTrace path.2.1 ++
        [.classicalOperation (BitWord.selectedCoordinate
          (execution := StoredBits.model services) (StoredBits.clearOp scratch).label)]) := by
  change (BitWord.instruction (allowAllocation := allowAllocation)
    (execution := StoredBits.model services) (StoredBits.clearOp scratch)).eventTrace path.1 ++
      (_ ++ (BitWord.instruction (allowAllocation := allowAllocation)
        (execution := StoredBits.model services) (StoredBits.clearOp scratch)).eventTrace
          path.2.2) = _
  rw [BitWord.bitWord_instruction_eventTrace (allowAllocation := allowAllocation),
    BitWord.bitWord_instruction_eventTrace (allowAllocation := allowAllocation)]

variable (control : EncodedBit encoding)
  (different : ∀ index, control.wire ≠ (word.bit index).wire)

private def positiveCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredBits.code (allowAllocation := allowAllocation)
    (StoredControlledPhase.native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch

private def positiveRecord (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (positiveCode (services := services) physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation)).Path :=
  StoredBits.record (allowAllocation := allowAllocation)
    (StoredControlledPhase.native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch store

private def positiveOperator (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  (StoredPhase.nativeAt physical sameWires
    (Word.PhaseCorrection.Controlled.positiveSequence physical .empty control word different
      (Word.PhaseCorrection.selected
        (fun index => ((store.read mask).bitGet index).toBool)))).matrix environment

private lemma positiveSelected_matrix (store : Store ctx)
    (separate : scratch.key ∉ mask.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.selected (StoredControlledPhase.native physical sameWires control word different)
      (StoredPhase.inputs mask) scratch store).matrix environment =
        positiveOperator physical sameWires word mask control different environment store := by
  rw [StoredBits.selected_original _ _ _ _ (fun _ => separate)]
  exact StoredControlledPhase.originalSelected_matrix physical sameWires control word different
    mask (List.finRange width) store environment

private lemma positiveCode_execute (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (positiveCode physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation)).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (positiveOperator physical sameWires word mask control different environment.quantum
          entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := positiveRecord physical sameWires word mask scratch control different
              entry.1 (allowAllocation := allowAllocation)
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  change (StoredBits.code (allowAllocation := allowAllocation)
    (StoredControlledPhase.native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch).execute environment Reference state = _
  rw [StoredBits.code_execute (allowAllocation := allowAllocation)]
  simp_rw [positiveSelected_matrix physical sameWires word mask scratch control different _
    separate environment.quantum]
  rfl

private def flipCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .unitary (StoredPhase.nativeAt physical sameWires
    ((GateSpec.x control).program physical .empty))

private def flipOperator (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  (StoredPhase.nativeAt physical sameWires
    ((GateSpec.x control).program physical .empty)).matrix environment

private def flipRecord (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (flipCode (services := services) physical sameWires control
      (allowAllocation := allowAllocation)).Path :=
  (store, ())

private lemma flipCode_execute
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (flipCode physical sameWires control (allowAllocation := allowAllocation)).execute
      environment Reference state =
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor
        (flipOperator physical sameWires control environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical
          (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) := by
  exact (Circuit.execute_unitary environment state
    (StoredPhase.nativeAt physical sameWires
      ((GateSpec.x control).program physical .empty))).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)

private def tailCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .seq (positiveCode physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation))
    (flipCode physical sameWires control (allowAllocation := allowAllocation))

private def tailRecord (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (tailCode (services := services) physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation)).Path :=
  let middle := positiveRecord physical sameWires word mask scratch control different store
    (allowAllocation := allowAllocation)
  (middle.1, (middle.2, ()))

private lemma tailCode_execute (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (tailCode physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation)).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (flipOperator physical sameWires control environment.quantum *
          positiveOperator physical sameWires word mask control different environment.quantum
            entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              let result := tailRecord physical sameWires word mask scratch control different
                entry.1 (allowAllocation := allowAllocation)
              (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services) (allowAllocation := allowAllocation)
    (positiveCode physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation))
    (flipCode physical sameWires control (allowAllocation := allowAllocation))
    (positiveRecord physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation))
    (fun store => flipRecord (services := services) physical sameWires control store
      (allowAllocation := allowAllocation))
    (positiveOperator physical sameWires word mask control different environment.quantum)
    (fun _ => flipOperator physical sameWires control environment.quantum) environment
    (fun reference _ _ initial => positiveCode_execute physical sameWires word mask scratch
      control different separate environment reference initial (allowAllocation := allowAllocation))
    (fun reference _ _ initial => by
      exact (flipCode_execute physical sameWires control environment reference initial
        (allowAllocation := allowAllocation)).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl)) Reference state
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Exactly two native X instructions enclose the whole paid controlled-Z mask schedule. -/
def negativeCode (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .seq (flipCode physical sameWires control (allowAllocation := allowAllocation))
    (tailCode physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation))

/-- The same actual full mask record also retains the two quantum flip paths. -/
def negativeRecord (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (negativeCode (services := services) physical sameWires control word different mask scratch
      (allowAllocation := allowAllocation)).Path :=
  let result := tailRecord physical sameWires word mask scratch control different store
    (allowAllocation := allowAllocation)
  (result.1, ((), result.2))

/-- The original exact zero-control phase character is interpreted on the complete original mask. -/
def negativeOperator (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width))
    (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (StoredPhase.nativeAt physical sameWires
    (Word.PhaseCorrection.Controlled.program physical .empty control word different false
      (fun index => ((store.read mask).bitGet index).toBool))).matrix environment

/-- The inactive-sector operator is exactly the original physical full-mask correction matrix. -/
lemma negativeOperator_matrix (control : EncodedBit encoding)
    (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width))
    (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    negativeOperator physical sameWires control word different mask environment store =
      (StoredPhase.nativeAt physical sameWires
        (Word.PhaseCorrection.Controlled.program physical .empty control word different false
          (fun index => ((store.read mask).bitGet index).toBool))).matrix environment := rfl

private lemma nativeAt_seq_matrix
    (first second : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (StoredPhase.nativeAt physical sameWires (first.seq second)).matrix environment =
      (StoredPhase.nativeAt physical sameWires second).matrix environment *
        (StoredPhase.nativeAt physical sameWires first).matrix environment := by
  simp only [StoredPhase.nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- Exact inactive feedback preserves arbitrary subnormalized CQ blocks and all prior history. -/
lemma negativeCode_execute (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (negativeCode physical sameWires control word different mask scratch
      (allowAllocation := allowAllocation)).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (negativeOperator physical sameWires control word different mask environment.quantum
          entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := negativeRecord physical sameWires control word different mask scratch
              entry.1 (allowAllocation := allowAllocation)
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services) (allowAllocation := allowAllocation)
    (flipCode physical sameWires control (allowAllocation := allowAllocation))
    (tailCode physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation))
    (fun store => flipRecord (services := services) physical sameWires control store
      (allowAllocation := allowAllocation))
    (tailRecord physical sameWires word mask scratch control different
      (allowAllocation := allowAllocation))
    (fun _ => flipOperator physical sameWires control environment.quantum)
    (fun store => flipOperator physical sameWires control environment.quantum *
      positiveOperator physical sameWires word mask control different environment.quantum store)
    environment
    (fun reference _ _ initial => by
      exact (flipCode_execute physical sameWires control environment reference initial
        (allowAllocation := allowAllocation)).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl))
    (fun reference _ _ initial => tailCode_execute physical sameWires word mask scratch control
      different separate environment reference initial (allowAllocation := allowAllocation))
    Reference state
  simp only [negativeOperator, Word.PhaseCorrection.Controlled.program,
    Word.PhaseCorrection.Controlled.sequence, Bool.false_eq_true, ite_false,
    nativeAt_seq_matrix, flipOperator, positiveOperator, mul_assoc] at actual ⊢
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Every structural caller read outside scratch survives the two flips and real mask copies. -/
lemma negativeRecord_other (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    (negativeRecord (services := services) physical sameWires control word different mask scratch
      store (allowAllocation := allowAllocation)).1.read observed = store.read observed :=
  StoredBits.record_other (allowAllocation := allowAllocation)
    (StoredControlledPhase.native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch store observed separate

/-- The inactive correction retains the entire original stored mask without a high-bit premise. -/
lemma negativeRecord_mask (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (store : Store ctx) (separate : scratch.key ∉ mask.storageKeys)
    (allowAllocation : Bool := true) :
    (negativeRecord (services := services) physical sameWires control word different mask scratch
      store (allowAllocation := allowAllocation)).1.read mask = store.read mask :=
  negativeRecord_other physical sameWires control word different mask scratch store mask separate
    (allowAllocation := allowAllocation)

/-- The actual final scratch clear occurs before the restoring quantum X. -/
lemma negativeRecord_scratch_zero (control : EncodedBit encoding)
    (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (store : Store ctx) (allowAllocation : Bool := true) :
    ((negativeRecord (services := services) physical sameWires control word different mask scratch
      store (allowAllocation := allowAllocation)).1.read (.storage scratch.toCStorageRef)).toBool =
        false :=
  StoredBits.record_scratch_zero (allowAllocation := allowAllocation)
    (StoredControlledPhase.native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch store

/-- Two actual outer X traces surround one complete paid controlled-Z schedule. -/
lemma negativeCode_eventTrace (control : EncodedBit encoding)
    (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    {allowAllocation : Bool}
    (path : (negativeCode (services := services) physical sameWires control word different mask
      scratch (allowAllocation := allowAllocation)).Path) :
    (negativeCode physical sameWires control word different mask scratch
      (allowAllocation := allowAllocation)).eventTrace path =
      (StoredPhase.nativeAt physical sameWires
        ((GateSpec.x control).program physical .empty)).eventTrace BitWord.model services ++
      ((StoredBits.code (allowAllocation := allowAllocation)
        (StoredControlledPhase.native physical sameWires control word different)
        (StoredPhase.inputs mask) scratch).eventTrace path.2.1 ++
        (StoredPhase.nativeAt physical sameWires
          ((GateSpec.x control).program physical .empty)).eventTrace BitWord.model services) := rfl

end

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask
