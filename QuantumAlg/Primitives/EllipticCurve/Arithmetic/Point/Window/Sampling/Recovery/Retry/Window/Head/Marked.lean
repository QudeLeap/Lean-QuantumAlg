/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Head.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.RowAdmission
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.RowProof

/-! # The actual retry head carries its affine basis and selected row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
    data.position services Reference state)

private def RetryEntryLegal
    (entry : PaidHeadInputRecord (RetryContext base capacity scalarWidth empty) services History) :
    Prop :=
  let witness := data.witness
  let pos := data.position
  let row := Window.Source.signedRowPoint witness (@chronologicalSecond scalarWidth pos)
    (@chronologicalTableIndex scalarWidth pos)
  let read := retry_window_division_read base capacity scalarWidth empty params within odd
    nontrivial pos
  divisionInputDomain witness row (entry.1.read read)

private def retry_actual_head_store
    (entry : PaidHeadInputRecord (RetryContext base capacity scalarWidth empty) services History) :=
  let position := data.position
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := retryResetResult base capacity scalarWidth empty
  let partition := retry_affine_head_partition capacity scalarWidth position
  let spec := original_field_specification data
  let head := actual_supported_fed_head_operator bank ports scratch partition services environment
    spec Reference state clear
  (head.record entry).1

private def marked_retry_head_record (external : Reference.Index)
    (entry : PaidHeadInputRecord (RetryContext base capacity scalarWidth empty) services History) :=
  let position := data.position
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let partition := retry_affine_head_partition capacity scalarWidth position
  let reference := original_affine_cut_reference data Reference external
  let fed := affine_fed_basis bank ports partition Reference data reference
  let actual := retry_actual_head_store base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data state clear entry
  let facts := actual_retry_fed_facts base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  let mark := certify_paid_terminal_row bank data
  fun row => mark rfl rfl actual row fed.1 facts.1.down facts.2.down


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
