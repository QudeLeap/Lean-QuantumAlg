/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ResultTrace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Write.Result

/-! # The actual inverse readout records its own bits while retaining every other result cell -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def writtenReadoutCoordinate {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (bit : Fin active) : BitPosition total :=
  (ports.stream, ports.position bit)

private lemma singleton_readout_index_mem : (Unit.unit : Unit) ∈ [Unit.unit] :=
  List.Mem.head []

private lemma written_readout_protection {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (before paid returned : Store ctx) (outcome : Bits active)
    (actual : returned = outcomeStore active ports paid outcome)
    (prior : ∀ position, readRetainedBit ports.results paid position =
      readRetainedBit ports.results before position) :
    WindowWriteTrace (Index := Unit) (width := fun _ => active) (fun _ =>
      writtenReadoutCoordinate ports)
      ports.results before returned [()] (outcome, ()) := by
  refine ⟨⟨fun bit => measured_write_records_current ports paid returned outcome actual bit,
      True.intro⟩, ?_⟩
  intro position absent
  have separated : ∀ bit, (ports.output bit).key ≠ (ports.results position).key := by
    intro bit equal
    have same := ports.results_injective equal
    have different := absent () singleton_readout_index_mem bit
    exact different same.symm
  have kept := window_outcomeStore_read_untouched active ports paid outcome
    (ports.results position).toCStorageRef separated
  subst returned
  exact (congrArg CShape.Value.toFin kept).trans (prior position)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
