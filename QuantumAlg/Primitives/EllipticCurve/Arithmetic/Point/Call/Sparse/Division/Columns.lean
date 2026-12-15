/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Restoration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Reset

/-! # Exact actual sparse division columns for both original numerical sectors. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section
open Execution (Store)
open EncodedBit.WindowLookup (resultSetConstant resultConstant)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

private lemma save_reference {services : ClassicalOracleModel}
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity) {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (physical.saveProgram .division) environment store)
      (1 : UnitaryOperator Reference)).applyVec (vector physical state reference) =
      vector physical
        (Save.Sparse.Control.enableStep params physical.within physical.odd state.1, state.2)
        reference := by
  apply native_reference physical (physical.saveProgram .division) environment.quantum
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  exact (Save.Sparse.Selected.realizes params physical.within physical.odd
    (physical.selector .division) (physical.selector_save_outside .division)
    environment.quantum).apply_encoded_ket state.1

lemma ordinary_before {services : ClassicalOracleModel}
    (data : Division.OrdinaryInput params capacity)
    (normalSelected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (physical.beforeOperator .division environment store)
      (1 : UnitaryOperator Reference)).applyVec
        (vector physical (Window.Control.restoreStep capacity physical.stream physical.width
          physical.widthBound (data.seed, tail)) reference) =
      vector physical
        (data.saved physical.odd physical.stream physical.width physical.widthBound tail)
        reference := by
  have normal := controlled_reference physical physical.normalProgram environment store
    (Window.Control.restoreStep capacity physical.stream physical.width physical.widthBound
      (data.seed, tail)) (data.forward, tail)
    (by rw [Window.Control.prepare_restore]
        exact data.forward_actual tail normalSelected environment.quantum) reference
  change (UnitaryOperator.prodTensor
    (physical.nativeOperator (physical.saveProgram .division) environment
      (physical.controlledRecord physical.normalProgram .temporary store).1 *
      physical.controlledOperator physical.normalProgram .temporary environment store)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← Circuit.reference_product, UnitaryOperator.mul_applyVec,
    normal]
  exact save_reference physical environment _
    (data.restored physical.stream physical.width physical.widthBound tail) reference

lemma inactive_before {services : ClassicalOracleModel} (state : Window.Raw capacity)
    (enable : (Window.Enable.outputBit capacity).get state = false)
    (digit : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound state = false)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin state.1)
    (control : state.1.1.1.1.control = false)
    (normal : (Frame.normalBit capacity).get state.1 = false)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (physical.beforeOperator .division environment store)
      (1 : UnitaryOperator Reference)).applyVec (vector physical state reference) =
      vector physical (Division.Inactive.saved params physical.within physical.odd state)
        reference := by
  have transfer := Division.Inactive.control_steps physical.stream physical.width
    physical.widthBound state enable digit
  have native : physical.normalProgram.applyNormalized environment.quantum
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Control.prepareStep capacity physical.stream physical.width
            physical.widthBound state)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode state)) := by
    rw [transfer.1]
    exact Division.Inactive.forward_fixed params physical.within state physical.nontrivial
      pool control normal environment.quantum
  have enclosed := controlled_reference physical physical.normalProgram environment store
    state state native reference
  rw [transfer.2] at enclosed
  change (UnitaryOperator.prodTensor
    (physical.nativeOperator (physical.saveProgram .division) environment
      (physical.controlledRecord physical.normalProgram .temporary store).1 *
      physical.controlledOperator physical.normalProgram .temporary environment store)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← Circuit.reference_product, UnitaryOperator.mul_applyVec, enclosed]
  exact save_reference physical environment _ state reference

lemma ordinary_backward {services : ClassicalOracleModel}
    (data : Division.OrdinaryInput params capacity)
    (normalSelected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (selected : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound (data.seed, tail) = true)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor
      (physical.controlledOperator physical.backwardProgram .temporary environment store)
      (1 : UnitaryOperator Reference)).applyVec
        (vector physical
          (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
            (data.saved physical.odd physical.stream physical.width physical.widthBound tail))
          reference) =
      vector physical (data.phaseInput physical.stream physical.width physical.widthBound tail)
        reference := by
  rw [Division.OrdinaryInput.phaseInput_actual]
  apply controlled_reference physical physical.backwardProgram environment store
  exact data.resetPrepared_backward physical.stream physical.width physical.widthBound tail
    physical.odd selected normalSelected environment.quantum

lemma ordinary_phase {services : ClassicalOracleModel}
    (data : Division.OrdinaryInput params capacity)
    (tail : Window.Address × Window.Extra capacity)
    (selected : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound (data.seed, tail) = true)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (physical.phaseOperator .division environment store)
      (1 : UnitaryOperator Reference)).applyVec
      (vector physical (data.phaseInput physical.stream physical.width physical.widthBound tail)
        reference) =
      WalshHadamard.walshSign
        (resultConstant (store.read (.storage physical.results.mask.toCStorageRef)))
        data.numerator •
        vector physical (data.phaseInput physical.stream physical.width physical.widthBound tail)
          reference := by
  have actual := Division.actual_phase_reference physical .division separate environment store
    (data.phaseInput physical.stream physical.width physical.widthBound tail)
    (data.phaseInput_numerator physical.stream physical.width physical.widthBound tail)
    (data.phaseInput_arithmetic physical.stream physical.width physical.widthBound tail)
    (fun _ => by
      change (Phase.Sparse.source params
        (data.phaseInput physical.stream physical.width physical.widthBound tail).1).val < _
      rw [Division.OrdinaryInput.phaseInput_source]
      exact data.bounded) reference
  change _ = WalshHadamard.walshSign _
    (Phase.Sparse.savedWord params physical.within
      (Phase.Enable.flag capacity (Phase.Enable.capacity_pos params physical.within))
      (data.phaseInput physical.stream physical.width physical.widthBound tail).1) • _ at actual
  rw [Division.OrdinaryInput.phaseInput_character data physical.stream physical.width
    physical.widthBound tail selected] at actual
  exact actual

lemma inactive_backward {services : ClassicalOracleModel} (state : Window.Raw capacity)
    (cleanA : Frame.work1 state.1 = 0)
    (flags : Save.Sparse.Selected.FlagsClean state.1)
    (enable : (Window.Enable.outputBit capacity).get state = false)
    (digit : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound state = false)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin state.1)
    (control : state.1.1.1.1.control = false)
    (normal : (Frame.normalBit capacity).get state.1 = false)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor
      (physical.controlledOperator physical.backwardProgram .temporary environment store)
      (1 : UnitaryOperator Reference)).applyVec
        (vector physical
          (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
            (Division.Inactive.saved params physical.within physical.odd state))
          reference) =
      vector physical (Division.Inactive.phaseInput physical.stream physical.width
        physical.widthBound state) reference := by
  apply controlled_reference physical physical.backwardProgram environment store
  exact Division.Inactive.resetPrepared_backward params physical.within physical.odd
    physical.stream physical.width physical.widthBound state cleanA flags enable digit
    physical.nontrivial pool control normal environment.quantum

lemma inactive_phase {services : ClassicalOracleModel} (state : Window.Raw capacity)
    (flags : Phase.Sparse.FlagsClean state.1)
    (enable : (Window.Enable.outputBit capacity).get state = false)
    (digit : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound state = false)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (physical.phaseOperator .division environment store)
      (1 : UnitaryOperator Reference)).applyVec
      (vector physical (Division.Inactive.phaseInput physical.stream physical.width
        physical.widthBound state) reference) =
      WalshHadamard.walshSign
        (resultConstant (store.read (.storage physical.results.mask.toCStorageRef)))
        (Frame.numerator state.1) •
        vector physical (Division.Inactive.phaseInput physical.stream physical.width
          physical.widthBound state) reference := by
  have actual := Division.actual_phase_reference physical .division separate environment store
    (Division.Inactive.phaseInput physical.stream physical.width physical.widthBound state)
    (by rw [Division.Inactive.phaseInput_label params physical.within physical.stream
          physical.width physical.widthBound state enable digit]; rfl)
    (Division.Inactive.phaseInput_arithmetic params physical.within physical.stream
      physical.width physical.widthBound state enable digit flags)
    (fun selected => by
      change (Phase.Enable.flag capacity (Phase.Enable.capacity_pos params physical.within)).get
        (Division.Inactive.phaseInput physical.stream physical.width
          physical.widthBound state).1 = true at selected
      rw [Division.Inactive.phaseInput_enabled params physical.within physical.stream
        physical.width physical.widthBound state enable digit] at selected
      contradiction) reference
  change _ = WalshHadamard.walshSign _
    (Phase.Sparse.savedWord params physical.within
      (Phase.Enable.flag capacity (Phase.Enable.capacity_pos params physical.within))
      (Division.Inactive.phaseInput physical.stream physical.width physical.widthBound state).1) • _
    at actual
  rw [Division.Inactive.phaseInput_character params physical.within physical.stream physical.width
    physical.widthBound state enable digit] at actual
  exact actual

lemma ordinary_saved_numerator (data : Division.OrdinaryInput params capacity)
    (tail : Window.Address × Window.Extra capacity)
    (selected : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound (data.seed, tail) = true) :
    Frame.numerator
      (data.saved physical.odd physical.stream physical.width physical.widthBound tail).1 =
      data.numerator := by
  rw [Division.OrdinaryInput.saved_label data physical.stream physical.width
    physical.widthBound tail physical.odd selected, Inversion.Normal.Readout.window_setWord]
  change Frame.numerator (Inversion.Call.withSavedWord _ _) = _
  rw [saved_numerator]
  exact (Division.restore_word capacity data.capacity_pos physical.stream physical.width
    physical.widthBound _ .numerator).trans
    (Inversion.Normal.Readout.output_numerator (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded)

lemma inactive_saved_numerator (state : Window.Raw capacity)
    (cleanA : Frame.work1 state.1 = 0)
    (flags : Save.Sparse.Selected.FlagsClean state.1)
    (enable : (Window.Enable.outputBit capacity).get state = false) :
    Frame.numerator (Division.Inactive.saved params physical.within physical.odd state).1 =
      Frame.numerator state.1 := by
  rw [Division.Inactive.saved_label params physical.within physical.odd state cleanA flags enable,
    Inversion.Normal.Readout.window_setWord]
  exact saved_numerator _ _

private def branch {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :=
  maskedBranch physical .division environment Reference original path

lemma ordinary_branch {services : ClassicalOracleModel} {History : Type}
    (data : Division.OrdinaryInput params capacity)
    (normalSelected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (selected : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound (data.seed, tail) = true)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec (branch (services := services) physical environment Reference original
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (vector physical (Window.Control.restoreStep capacity physical.stream physical.width
        physical.widthBound (data.seed, tail)) reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        vector physical (Swap.windowStep capacity
          (data.phaseInput physical.stream physical.width physical.widthBound tail)) reference := by
  let saved := data.saved physical.odd physical.stream physical.width physical.widthBound tail
  let recovered := data.phaseInput physical.stream physical.width physical.widthBound tail
  refine reset_column physical .division environment original seed outcome reference _
    saved (Swap.windowStep capacity recovered) data.numerator
    (ordinary_saved_numerator physical data tail selected)
    (ordinary_before physical data normalSelected tail environment original.1 reference) ?_
  intro store mask
  exact division_tail physical environment store outcome data.numerator mask reference _ recovered
    (ordinary_backward physical data normalSelected tail selected environment store reference)
    (fun input => ordinary_phase physical data tail selected separate environment input reference)

lemma inactive_branch {services : ClassicalOracleModel} {History : Type}
    (state : Window.Raw capacity)
    (cleanA : Frame.work1 state.1 = 0)
    (flags : Save.Sparse.Selected.FlagsClean state.1)
    (enable : (Window.Enable.outputBit capacity).get state = false)
    (digit : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound state = false)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin state.1)
    (control : state.1.1.1.1.control = false)
    (normal : (Frame.normalBit capacity).get state.1 = false)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec (branch (services := services) physical environment Reference original
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (vector physical state reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        vector physical (Swap.windowStep capacity
          (Division.Inactive.phaseInput physical.stream physical.width physical.widthBound state))
        reference := by
  let saved := Division.Inactive.saved params physical.within physical.odd state
  let recovered := Division.Inactive.phaseInput physical.stream physical.width
    physical.widthBound state
  refine reset_column physical .division environment original seed outcome reference state
    saved (Swap.windowStep capacity recovered) (Frame.numerator state.1)
    (inactive_saved_numerator physical state cleanA flags enable)
    (inactive_before physical state enable digit pool control normal environment original.1
      reference) ?_
  intro store mask
  exact division_tail physical environment store outcome (Frame.numerator state.1) mask
    reference _ recovered
    (inactive_backward physical state cleanA flags enable digit pool control normal
      environment store reference)
    (fun input => inactive_phase physical state flags enable digit separate environment
      input reference)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
