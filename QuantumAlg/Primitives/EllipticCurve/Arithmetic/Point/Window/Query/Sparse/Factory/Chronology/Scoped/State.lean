/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Reflection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Query.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Queries
import all QuantumAlg.Core.Execution.Instrument.Comparison.Workspace

/-! # Compare the complete original and fixed six-query return on their actual retained bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution Execution.ClassicalWorkspace EncodedBit EncodedBit.WindowLookup
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

namespace Query.Sparse.Source.WindowProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (parityRoles : ∀ index, (data.feedback.parity index).role = .workspace)
  (services : ClassicalOracleModel) (reflection : WindowNative capacity)
  (environment : (Call.Control.model services).Environment)

private def queryFromPorts (occurrence : Fin 6) : Circuit (Call.Control.model services) ctx ctx :=
  RuntimeTable.FixedInsertion.Word.selected (services := services)
    (data.source.parameters occurrence) data.physical.bank wires parityRoles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within occurrence)

private def selectedChildren : Chain.Program.Children (Call.Control.model services) ctx false :=
  { data.commonChainChildren with reflect := data.physical.native reflection }

private lemma query_sameStore (occurrence : Fin 6) :
    Circuit.SameOutcomes environment
      (left := data.queryFromPorts wires parityRoles services occurrence)
      (right := (data.selectedChildren services reflection).query occurrence)
      (fun _ => ()) (fun _ => ()) :=
  data.source.scoped_sameQueryStore params data.physical.within occurrence data.physical.bank wires
    parityRoles data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask environment

/-- Full native arithmetic and every new scoped query agree on their actual retained output. -/
lemma scopedChain_sameStore :
    Circuit.SameOutcomes environment
      (left := ((data.selectedChildren services reflection).withScopedQueries
        (data.queryFromPorts wires parityRoles services)).circuit)
      (right := (data.selectedChildren services reflection).circuit)
      (fun _ => ()) (fun _ => ()) :=
  Chain.Program.Children.withScopedQueries_sameStore (data.selectedChildren services reflection)
    (data.queryFromPorts wires parityRoles services) environment
    (query_sameStore data wires parityRoles services reflection environment)

end Query.Sparse.Source.WindowProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
