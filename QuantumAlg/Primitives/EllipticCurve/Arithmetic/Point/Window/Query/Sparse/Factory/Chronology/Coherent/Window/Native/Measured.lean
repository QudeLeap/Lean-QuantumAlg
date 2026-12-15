/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Arithmetic

/-! # The complete measured operator uses the affine column from its own paid record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open ClassicalRoutines.EllipticCurve.WindowTables
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] actual_supported_fed_head_data bankTerminalColumnData

private def loaded_native_arithmetic_at_affine_label
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (fed : ((sparseSeededContext outer capacity high low).register.prod
      (S.prod Reference)).Index) :=
  let spec := original_field_specification data
  let width := terminal_column_width bank
  let arithmetic := native_arithmetic_action_in_paid_head (scalarWidth := scalarWidth) bank
    ports scratch digits services environment spec Reference state clear
  fun entry outcome =>
    arithmetic entry outcome data.witness data.offset data.branch data.position fed
      data.sameModulus width data.valid data.good data.large

private def loaded_actual_affine_domain {params : Arithmetic.Sparse.Parameters}
    {capacity high low scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (store : Store ctx) (basis : ctx.register.Index) : Prop :=
  ChronologicalRowDomain column.physical column.table data.witness data.offset data.branch
    data.position store basis

/-- Read the store component of the exact prepared head record. -/
private def native_head_record_store {Entry Tail : Type} {ctx : RuntimeCtx .quantum}
    (observe : Entry → Store ctx × Tail) (entry : Entry) : Store ctx :=
  (observe entry).1

/-- Apply the affine row domain to the store carried by the original head record. -/
private def loaded_affine_domain_of_head_record {Entry Tail : Type}
    {params : Arithmetic.Sparse.Parameters} {capacity high low scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (observe : Entry → Store ctx × Tail) (entry : Entry) (basis : ctx.register.Index) : Prop :=
  loaded_actual_affine_domain column data (native_head_record_store observe entry) basis

/-- Project the record function before specializing to the physical seeded context. -/
private abbrev loaded_affine_domain_of_scoped_head {Entry Tail : Type} [Fintype Entry]
    {params : Arithmetic.Sparse.Parameters} {capacity high low scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    [Fintype (Store ctx × Tail)] {R S : Register} {input : ExecutionState Entry R}
    (column : WindowProgramData params capacity high low ctx bounded)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (head : ScopedUnitaryHead (Prepared := Store ctx × Tail) (S := S) input)
    (entry : Entry) (basis : ctx.register.Index) : Prop :=
  loaded_affine_domain_of_head_record column data head.record entry basis

/-- Apply a measured column certificate to the lifted arithmetic fact for the same row. -/
private def measured_certificate_from_lifted_arithmetic {Entry Outcome Readout : Type}
    (certificate : AffinePointNativeMeasure Entry Outcome Readout)
    (entry : Entry) (outcome : Outcome) (readout : Readout)
    (arithmetic : PLift (certificate.arithmetic entry outcome)) :
    PLift (certificate.measured entry outcome readout) :=
  certificate.prove entry outcome readout arithmetic.down

section Pointwise

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total before later scalarWidth : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [historyFinite : Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))
  (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
  (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (reference : (S.prod Reference).Index)

private def native_measure_affine_domain
    (entry : AffinePointNativeRecord (outer := outer) services History) : Prop :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let head := actual_supported_fed_head_operator bank ports scratch digits services environment
    (original_field_specification data) Reference state clear
  let column := bankTerminalColumnData bank
  let fed := affine_fed_basis bank ports digits Reference data reference
  loaded_affine_domain_of_scoped_head column data head entry fed.1

private def native_affine_measurement_at :=
  let result := affine_native_result_basis bank ports coordinates Reference data reference
  let words := current_original_words data
  let spec := original_field_specification data
  @native_measured_column_certificate params capacity rowCount high low total before later
    outer bank ports scratch S coordinates services environment spec Reference History
    historyFinite state clear words.1 words.2 reference result

private def native_original_arithmetic_at
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (outcome : AffinePointNativeOutcome bank services)
    (valid : native_measure_affine_domain bank ports scratch coordinates services environment
      Reference state clear data reference entry) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let fed := affine_fed_basis bank ports digits Reference data reference
  let math := loaded_native_arithmetic_at_affine_label bank ports scratch digits services
    environment Reference state clear data fed
  math entry outcome valid

-- Both uses of the caller domain refer to the same retained record predicate.
attribute [local irreducible] native_measure_affine_domain

private def paid_measured_original_column_at
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (outcome : AffinePointNativeOutcome bank services) (readout : Bits (seedActiveWidth high low))
    (valid : @native_measure_affine_domain params capacity rowCount high low total before later
      scalarWidth outer bank ports scratch S coordinates services environment Reference History
      historyFinite state clear data reference entry) :=
  let certificate := native_affine_measurement_at bank ports scratch coordinates services
    environment Reference state clear data reference
  let arithmetic := native_original_arithmetic_at bank ports scratch coordinates services
    environment Reference state clear data reference entry outcome valid
  let observed := measured_certificate_from_lifted_arithmetic certificate entry outcome readout
  observed arithmetic

end Pointwise

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
