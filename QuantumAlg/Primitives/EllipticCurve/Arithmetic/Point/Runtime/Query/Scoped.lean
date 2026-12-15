/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Scoped.Targets
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Targeted
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Targeted.Equivalence
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Registers.Total
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame

/-! # The actual runtime-modulus query uses scoped table copies and the unchanged arithmetic word -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

open Execution EncodedBit EncodedBit.WindowLookup
open RuntimeTable.FixedInsertion
open MAU.Inversion.SharedEEA.Scanned
open MAU.Multiplication.RuntimeModulus
open RuntimeBank

noncomputable section

private lemma history_encoding_onto (width count : Nat) :
    Function.Surjective (Bank.historyEncoding width count).encode := by
  induction count with
  | zero => exact fun value => ⟨value, rfl⟩
  | succ prior onto =>
      exact product_total _ _ onto (fun value => ⟨value, rfl⟩)

private lemma runtime_prefix_encoding_onto (w : Nat) :
    Function.Surjective (RuntimeBank.prefixEncoding w).encode :=
  product_total _ _
    (product_total _ _ (fun value => ⟨value, rfl⟩)
      (product_total _ _
        (product_total _ _ bool_total (product_total _ _ bool_total
          (product_total _ _ bool_total bool_total)))
        (product_total _ _ (fun value => ⟨value, rfl⟩) (history_encoding_onto (w + 1) w))))
    (Window.encoding_surjective (w + 1))

namespace DivisionParameters

variable {ctx : RuntimeCtx .quantum} {w : Nat} (query : DivisionParameters w ctx)
  (bank : OwnedBank ctx)
  (sameWindow : (Initialization.windowLayout w).toQuantum.wires = bank.layout.wires)
  (occurrence : Fin 6)

private abbrev storedQueryParameters :=
  storedParameters w query.stream query.highRemaining query.lowWidth query.bounded query.fits
    query.sameWires query.frame.arrays (query.feedback.queryOutput (Nat.le_succ w))
    query.feedback.queryMask query.feedback.parity query.feedback.temporary occurrence

private abbrev storedQueryBody :=
  nativeBody w query.stream query.highRemaining query.lowWidth query.bounded query.fits
    query.sameWires occurrence

private def storedQueryTargets : QueryTargets (storedQueryParameters query occurrence) where
  result := runtimeQueryResultTarget query.stream .work1 query.highRemaining query.lowWidth
    query.bounded query.fits bank sameWindow
  lowWord := runtimeQueryLowTarget query.stream .work1 query.highRemaining query.lowWidth
    query.bounded query.fits bank sameWindow
  result_matches := runtime_query_result_matches_full_wires query.stream .work1 query.highRemaining
    query.lowWidth query.bounded query.fits bank sameWindow
  low_matches := runtime_query_low_matches_full_wires query.stream .work1 query.highRemaining
    query.lowWidth query.bounded query.fits bank sameWindow

variable (roles : ∀ index, (query.feedback.parity index).role = .workspace)
  (separate : ∀ index,
    (query.feedback.queryOutput (Nat.le_succ w) index).key ≠ query.feedback.queryMask.key)
  {services : ClassicalOracleModel}

private def scopedRuntimeQuery :
    Circuit (StoredWordInput.model services) ctx ctx :=
  targetedScopedCircuit (services := services) (storedQueryParameters query occurrence)
    (storedQueryTargets query bank sameWindow occurrence)
    roles query.feedback.parityDistinct (query.feedback.queryOutput_injective (Nat.le_succ w))
    separate (storedQueryBody query occurrence)

private lemma scoped_runtime_query_same_store
    (environment : (StoredWordInput.model services).Environment) :
    Circuit.SameOutcomes environment
      (left := scopedRuntimeQuery query bank sameWindow occurrence roles separate)
      (right := originalQueryCode (services := services) query occurrence)
      (fun _ => ()) (fun _ => ()) :=
  Circuit.SameOutcomes.map environment
    (targeted_sameOutcomes (storedQueryParameters query occurrence)
      (storedQueryTargets query bank sameWindow occurrence)
      roles query.feedback.parityDistinct (query.feedback.queryOutput_injective (Nat.le_succ w))
      separate (runtime_prefix_encoding_onto w) (storedQueryBody query occurrence) environment)
    (fun _ => ())

end DivisionParameters

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
