/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.OutputCoordinate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # The literal sparse bank uses the declared chronological readout cells and phase clock -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma chronological_bank_original_stream
    (index : WindowIndex (scalarWidth + 4)) :
    (chronologicalBankProgramData base capacity scalarWidth empty params within odd nontrivial
      index).stream = index.stream := rfl

private lemma retained_ports_original_schedule
    {count high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity count high low ctx)
    (fit : start + seedActiveWidth high low ≤ total)
    (position : Fin (completedWindowCount total))
    (stream : bank.stream = (chronologicalIndex total position).stream)
    (first : start = (chronologicalIndex total position).start)
    (active : seedActiveWidth high low = windowSourceWidth capacity position) :
    ScheduledPhasePorts capacity position (retainedWindowPorts bank total start fit) := by
  constructor
  · exact stream
  · exact first
  · exact active

private lemma literal_sparse_window_phase_ports
    (position : Fin (completedWindowCount (scalarWidth + 4))) :
    let index := chronologicalIndex (scalarWidth + 4) position
    let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
      index
    @ScheduledPhasePorts (chronologicalRetainedContext base capacity scalarWidth empty)
      (scalarWidth + 4) (windowSourceWidth capacity position) capacity position ports :=
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within
    odd nontrivial index
  let stream := chronological_bank_original_stream base capacity scalarWidth empty params within
    odd nontrivial index
  retained_ports_original_schedule capacity params bank
    (chronological_window_within index capacity) position stream rfl rfl

private def literal_sparse_window_phase_lengths
    (position : Fin (completedWindowCount (scalarWidth + 4))) :=
  let index := chronologicalIndex (scalarWidth + 4) position
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let native := literal_sparse_window_phase_ports base capacity scalarWidth empty params within
    odd nontrivial position
  window_phase_lengths_at_cut capacity position ports native

private def literal_sparse_window_output_coordinates
    (index : WindowIndex (scalarWidth + 4)) :=
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let width := (retained_window_actual_width capacity index).symm
  fun bit => PLift.up (retained_port_is_scheduled_coordinate capacity index ports rfl rfl width bit)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
