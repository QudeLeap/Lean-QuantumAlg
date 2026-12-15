/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # The whole retained window preserves each protected original read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {ctx : RuntimeCtx .quantum} (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (totalBits : Nat) {shape : CShape} (read : CInputRef ctx shape)

private abbrev retainedOriginalRead :=
  MeasurementCells.liftInput 2 read (retainedCellCount totalBits)

private lemma retained_work_free_for_read
    (free : ∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys) :
    ∀ key ∈ (retainWindowBankData bank totalBits).frame.workKeys,
      key ∉ (retainedOriginalRead totalBits read).storageKeys := by
  let count := retainedCellCount totalBits
  let lift := windowResultTransport ctx count
  have frame : (retainWindowBankData bank totalBits).frame = bank.frame.transport lift := rfl
  have work := (congrArg Outer.Frame.workKeys frame).trans
    (Outer.Frame.workKeys_transport bank.frame lift)
  have reads := MeasurementCells.liftInput_storageKeys 2 read count
  intro key member bad
  exact free key ((congrArg (List.Mem key) work).mp member)
    ((congrArg (List.Mem key) reads).mp bad)

private lemma inverse_circuit_preserves_reads
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (free : ∀ index, (ports.output index).key ∉ read.storageKeys) :
    CircuitReadSupport environment read valid
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports) := by
  intro Reference History _ state supported
  exact actual_inverse_preserves_reads ports environment Reference state read valid free supported

variable (start : Nat) (within : start + (high + low + 1) ≤ totalBits)
  {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
  (valid : shape.Value → Prop)

private lemma retained_reset_reads :
    CircuitReadSupport environment (retainedOriginalRead totalBits read) valid
      (retainedWindowReset bank totalBits start within services) := by
  intro Reference History _ state supported
  let count := retainedCellCount totalBits
  exact actual_window_reset_preserves_reads (retainedOriginalRead totalBits read) valid
    services environment (retainedWindowPorts bank totalBits start within)
    (MeasurementCells.reference ctx 2 count 0)
    (MeasurementCells.reference_not_mem_liftInput 2 read count 0) state supported

private lemma result_keys_avoid_of_eq {ctx : RuntimeCtx .quantum} {Position : Type}
    (first second : Position → CWriteRef ctx (.finite 2)) (same : first = second)
    (keys : List StorageKey) (free : ∀ position, (second position).key ∉ keys) :
    ∀ position, (first position).key ∉ keys := by
  subst second
  exact free

private lemma retained_results_avoid_lifted_input {ctx : RuntimeCtx .quantum}
    (totalBits : Nat) {shape : CShape} (read : CInputRef ctx shape) :
    ∀ position, (retainedWindowResults ctx totalBits position).key ∉
      (retainedOriginalRead totalBits read).storageKeys :=
  fun position => MeasurementCells.reference_not_mem_liftInput 2 read
    (retainedCellCount totalBits) (windowResultIndex totalBits position)

private lemma result_family_avoids_lifted_input
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports (MeasurementCells.context ctx 2 (retainedCellCount totalBits)) totalBits active)
    (same : ports.results = retainedWindowResults ctx totalBits)
    {shape : CShape} (read : CInputRef ctx shape) :
    ∀ bit, (ports.output bit).key ∉ (retainedOriginalRead totalBits read).storageKeys := by
  let keys := (retainedOriginalRead totalBits read).storageKeys
  exact ports_output_keys_avoid ports keys
    (result_keys_avoid_of_eq _ _ same keys (retained_results_avoid_lifted_input totalBits read))

private lemma retained_inverse_outputs_avoid_original :
    let ports := retainedWindowPorts bank totalBits start within
    ∀ bit : Fin (high + low + 1),
      (ports.output bit).key ∉ (retainedOriginalRead totalBits read).storageKeys :=
  result_family_avoids_lifted_input (retainedWindowPorts bank totalBits start within) rfl read

private lemma retained_inverse_reads :
    CircuitReadSupport environment (retainedOriginalRead totalBits read) valid
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) (retainedWindowPorts bank totalBits start within)) :=
  inverse_circuit_preserves_reads (retainedWindowPorts bank totalBits start within)
    environment (retainedOriginalRead totalBits read) valid
    (retained_inverse_outputs_avoid_original bank totalBits read start within)

private lemma retained_window_reads (spec : ClassicalAlgorithms.Modular.ModulusSpec capacity)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys) :
    CircuitReadSupport environment (retainedOriginalRead totalBits read) valid
      (retainedWindowBlock bank totalBits start within services) := by
  let observed := retainedOriginalRead totalBits read
  let compose := circuit_seq_read_support (allowAllocation := true) environment observed valid
  have reset := retained_reset_reads bank totalBits read start within environment valid
  have point := actual_common_bank_reads (retainWindowBankData bank totalBits) environment spec
    observed valid (retained_work_free_for_read bank totalBits read workFree)
  have inverse := retained_inverse_reads bank totalBits read start within environment valid
  exact compose _ _ reset (compose _ _ point inverse)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
