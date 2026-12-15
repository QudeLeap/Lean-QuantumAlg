/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Store

/-! # The actual measured suffix preserves both prior streams and writes the selected new slice -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma window_output_avoids_position {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active) (previous : BitPosition total)
    (untouched : previous.1 ≠ ports.stream ∨ previous.2.val < ports.start)
    (current : Fin active) :
    (ports.output current).key ≠ (ports.results previous).key := by
  intro equal
  have same := ports.results_injective equal
  rcases untouched with stream | time
  · exact stream (congrArg Prod.fst same).symm
  · have position := congrArg (fun tag : BitPosition total => tag.2.val) same
    change ports.start + current.val = previous.2.val at position
    omega

private lemma measured_write_preserves_prior {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (original paid returned : Store ctx) (outcome : Bits active)
    (record : returned = outcomeStore active ports paid outcome)
    (previous : BitPosition total)
    (untouched : previous.1 ≠ ports.stream ∨ previous.2.val < ports.start)
    (before : paid.read (.storage (ports.results previous).toCStorageRef) =
      original.read (.storage (ports.results previous).toCStorageRef)) :
    returned.read (.storage (ports.results previous).toCStorageRef) =
      original.read (.storage (ports.results previous).toCStorageRef) := by
  subst returned
  exact (window_outcomeStore_read_untouched active ports paid outcome
    (ports.results previous).toCStorageRef
    (window_output_avoids_position ports previous untouched)).trans before

private lemma measured_write_records_current {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (paid returned : Store ctx) (outcome : Bits active)
    (record : returned = outcomeStore active ports paid outcome) (current : Fin active) :
    (returned.read (.storage (ports.output current).toCStorageRef)).toFin =
      tupleCoordinates active outcome current := by
  subst returned
  exact Fin.ext (window_outcomeStore_binary_read ports paid outcome current)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
