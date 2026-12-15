/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame

/-! # Actual chronological sparse matrices from the real stored division inputs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve QuantumFourierTransform.Semiclassical.Window

noncomputable section

open ClassicalRoutines.EllipticCurve.WindowTables in
private lemma retained_bank_work_avoids_offset
    {params : Arithmetic.Sparse.Parameters} {capacity count high low : Nat}
    {ctx : RuntimeCtx .quantum} (bank : BankScopeProgramData params capacity count high low ctx)
    (totalBits : Nat) (offset : CInputRef ctx (PointEquality.RawPointShape capacity))
    (original : BankOffsetWorkFree bank offset) :
    BankOffsetWorkFree (retainWindowBankData bank totalBits)
      (MeasurementCells.liftInput 2 offset (Nat.add (Nat.mul 2 totalBits) 1)) := by
  intro key member
  let cellCount := Nat.add (Nat.mul 2 totalBits) 1
  let lift := windowResultTransport ctx cellCount
  let after := retainWindowBankData bank totalBits
  have frame : after.frame = Outer.Frame.transport bank.frame lift := rfl
  have keys := (congrArg Outer.Frame.workKeys frame).trans
    (Outer.Frame.workKeys_transport bank.frame lift)
  have old := (congrArg (List.Mem key) keys).mp member
  rw [MeasurementCells.liftInput_storageKeys]
  exact original key old

variable
  (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : ChronologicalPosition scalarWidth)

private lemma chronological_offset_work_free :
    BankOffsetWorkFree (currentBank base capacity scalarWidth empty params within odd
      nontrivial position) (retainedStoredOffset base capacity scalarWidth empty) :=
  retained_bank_work_avoids_offset
    (leftBank base capacity scalarWidth empty params within odd nontrivial position)
    (scalarWidth + 4) (originalStoredOffset base capacity scalarWidth empty)
    (original_factory_work_avoids_offset base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State (chronologicalRetainedContext base capacity scalarWidth empty) Reference
    (services.HiddenState × History))
  (witness : Input.Witness capacity scalarWidth)

private abbrev actualChronologicalSeed :=
  chronologicalBankSource position
    (currentBank base capacity scalarWidth empty params within odd nontrivial position)
    (currentPorts base capacity scalarWidth empty params within odd nontrivial position)
    (currentScratch base capacity scalarWidth empty) services environment Reference state

private abbrev actualChronologicalOffset :=
  chronologicalObservedOffset position (retainedStoredOffset base capacity scalarWidth empty)

private abbrev actualChronologicalLabels :=
  chronologicalLabels
    (actualChronologicalSeed base capacity scalarWidth empty params within odd nontrivial position
      services environment Reference state)
    witness (actualChronologicalOffset base capacity scalarWidth empty position) position

private abbrev actualChronologicalSelected :=
  chronologicalSelected
    (actualChronologicalSeed base capacity scalarWidth empty params within odd nontrivial position
      services environment Reference state)
    witness (actualChronologicalOffset base capacity scalarWidth empty position) position

private abbrev ChronologicalWindowReady :=
  ChronologicalDivisionReads position
    (currentBank base capacity scalarWidth empty params within odd nontrivial position)
    (retainedStoredOffset base capacity scalarWidth empty)
    (currentPorts base capacity scalarWidth empty params within odd nontrivial position)
    (currentScratch base capacity scalarWidth empty) services environment Reference state witness

/-- The real indexed execution and its numerical prediction use the same path type. -/
private def ActualChronologicalWindowBlocks : Prop :=
    let index := sparseIndex position
    let code := chronologicalWindowCode base capacity scalarWidth empty params within odd
      nontrivial services index
    let labels := actualChronologicalLabels base capacity scalarWidth empty params within odd
      nontrivial position services environment Reference state witness
    let selected := actualChronologicalSelected base capacity scalarWidth empty params within odd
      nontrivial position services environment Reference state witness
    (fun result => ((code.execute environment Reference state).block result).matrix) =
      fun result => chronologicalNestedPrediction base capacity scalarWidth empty params within
        odd nontrivial index services environment Reference state labels selected
          (threeStepRecordEquiv.symm result)

private lemma actual_chronological_window_numerical_support
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (ready : ChronologicalWindowReady base capacity scalarWidth empty params within odd
      nontrivial position services environment Reference state witness) :
    ChronologicalNumericalSupport position
      (currentBank base capacity scalarWidth empty params within odd nontrivial position)
      (retainedStoredOffset base capacity scalarWidth empty)
      (currentPorts base capacity scalarWidth empty params within odd nontrivial position)
      (currentScratch base capacity scalarWidth empty) services environment Reference state
        witness := by
  let bank := currentBank base capacity scalarWidth empty params within odd nontrivial position
  let ports := currentPorts base capacity scalarWidth empty params within odd nontrivial position
  let scratch := currentScratch base capacity scalarWidth empty
  let offset := retainedStoredOffset base capacity scalarWidth empty
  have workFree : BankOffsetWorkFree bank offset :=
    chronological_offset_work_free base capacity scalarWidth empty params within odd nontrivial
      position
  have sameStream : bank.stream = (sparseIndex position).stream := rfl
  exact chronological_bank_numerical_support position bank offset ports scratch
    services environment Reference state witness large workFree sameStream ready

/-- The full indexed window matrix uses the real returned path and numerical
column at each seeded row that matches an admissible prefix. -/
private lemma actual_chronological_window_full_blocks
    (sameModulus : Arithmetic.Sparse.modulus params = witness.curve.field.modulus)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (ready : ChronologicalWindowReady base capacity scalarWidth empty params within odd
      nontrivial position services environment Reference state witness) :
    ActualChronologicalWindowBlocks base capacity scalarWidth empty params within odd nontrivial
      position services environment Reference state witness := by
  delta ActualChronologicalWindowBlocks
  intro index code labels selected
  have supported := actual_chronological_window_numerical_support base capacity scalarWidth empty
    params within odd nontrivial position services environment Reference state witness large ready
  exact chronological_window_full_blocks base capacity scalarWidth empty params within odd
    nontrivial index services environment Reference state labels selected sameModulus supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
