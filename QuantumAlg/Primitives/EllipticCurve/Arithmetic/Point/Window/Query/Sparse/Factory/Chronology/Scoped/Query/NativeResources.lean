/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.GateBounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Gates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Time
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.Circuit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs

/-! # Native gate and quantum-time bounds for each original scoped query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit EncodedBit.WindowLookup

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (parityRoles : ∀ index, (data.feedback.parity index).role = .workspace)
  (services : ClassicalOracleModel)

/-- Every one of the six actual occurrences uses the existing scoped native gate bound. -/
lemma physicalScopedQuery_gateCount_le (occurrence : Fin 6) (focus : AlgorithmGate.Coordinate) :
    let query := data.physicalScopedQuery wires parityRoles services occurrence
    let arithmetic := data.source.body params data.physical.within occurrence
    ∀ path : query.Path,
      ResourcePool.count (model := Call.Control.model services) (.gate focus)
        (query.resourcePool path) ≤
        RuntimeTable.FixedLookup.gateLimit (highRemaining + lowWidth) capacity focus +
          (ResourcePool.count (model := Call.Control.model services) (.gate focus)
            (arithmetic.eventCost BitWord.model services) +
            RuntimeTable.FixedInsertion.unlookupGateLimit (wordWidth := capacity)
              (lowWidth := lowWidth) (highRemaining := highRemaining) (services := services)
              focus) := by
  intro query arithmetic path
  exact RuntimeTable.FixedInsertion.Word.selected_gateCount_le (services := services)
    (data.source.parameters occurrence) data.physical.bank wires parityRoles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask arithmetic focus path

/-- Each occurrence charges the true serial scopes and its actual arithmetic depth. -/
lemma physicalScopedQuery_quantumTime_le (occurrence : Fin 6) :
    let query := data.physicalScopedQuery wires parityRoles services occurrence
    let parameters := data.source.parameters occurrence
    let arithmetic := data.source.body params data.physical.within occurrence
    ∀ path : query.Path,
      query.quantumTime path ≤
        RuntimeTable.FixedInsertion.loadTime (highRemaining + lowWidth) parameters.height +
          (arithmetic.evaluatedEventDepth Resource.Event.quantumDuration +
            RuntimeTable.FixedInsertion.unlookupTime highRemaining lowWidth) := by
  intro query parameters arithmetic path
  exact RuntimeTable.FixedInsertion.Word.selected_quantumTime_le (services := services)
    parameters data.physical.bank wires parityRoles data.feedback.parityDistinct
    data.feedback.outputDistinct (Sequence.feedbackResults data.feedback).outsideMask
    arithmetic path

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
