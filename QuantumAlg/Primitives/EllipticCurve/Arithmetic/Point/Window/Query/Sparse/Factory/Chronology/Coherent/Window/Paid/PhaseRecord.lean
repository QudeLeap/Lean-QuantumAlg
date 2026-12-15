/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.AdvancePhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.End.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.StoreAlignment
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.ResultReads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Read

/-! # The measured phase uses the same sparse arithmetic record and physical result cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks

section Retained

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (within : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank within state)
    (entry : RetainedReadoutEntry ctx total services History)
    (outcomes : SparsePhaseOutcome bank total services)

private lemma sparse_phase_bank_preserves_prior_results :
    let bankStore := sparse_phase_bank_record_store bank within coordinates services environment
      spec Reference state clear entry outcomes
    ∀ position, read_result_cell (retainedWindowResults ctx total) bankStore position =
      read_result_cell (retainedWindowResults ctx total) entry.1 position := by
  intro bankStore position
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let law := @retained_bank_preserves_result params capacity rowCount high low total start
    ctx bank within S (sourceSavedRegister before later) partition services environment spec
    Reference History _ state clear position
  dsimp only [bankStore, sparse_phase_bank_record_store, read_result_cell]
  exact law entry outcomes.1

private def sparse_paid_phase_reads_in_window :=
  let stores := sparse_paid_phase_stores bank within coordinates services environment spec
    Reference state clear entry outcomes
  let returned := sparse_phase_bank_record_store bank within coordinates services environment
    spec Reference state clear entry outcomes
  let same := sparse_paid_phase_matches_bank_store bank within coordinates services environment
    spec Reference state clear entry outcomes
  let prior := sparse_phase_bank_preserves_prior_results bank within coordinates services
    environment spec Reference state clear entry outcomes
  let align := @preserved_result_reads_after_alignment (RetainedReadoutCtx ctx total) total
    (seedActiveWidth high low)
  let checked := align (retainedWindowPorts bank total start within)
    (retainedWindowResults ctx total) entry.1 stores.paid returned rfl same.down prior
  PLift.up checked

private def sparse_window_actual_phase_record
    (source : Branch total) (digit : Bits (seedActiveWidth high low))
    (entry : RetainedReadoutEntry ctx total services History)
    (outcomes : SparsePhaseOutcome bank total services) :=
  let stores := sparse_paid_phase_stores bank within coordinates services environment spec
    Reference state clear entry outcomes
  let same := sparse_paid_phase_reads_in_window bank within coordinates services environment
    spec Reference state clear entry outcomes
  let ports := retainedWindowPorts bank total start within
  let certify := @certify_paid_phase_stores (RetainedReadoutCtx ctx total) total
    (seedActiveWidth high low) ports outcomes.2
  certify stores entry.1 digit source same.down

end Retained

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
