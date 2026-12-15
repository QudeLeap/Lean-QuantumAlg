/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Resources.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.Charge

/-! # Classical work along the six measured queries and two sparse arithmetic calls -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit EncodedBit.WindowLookup.RuntimeTable

noncomputable section

private abbrev operations {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {alloc : Bool} (code : Circuit (Call.Control.model services) ctx ctx alloc)
    (path : code.Path) :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight (code.resourcePool path)

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

variable (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ index, (data.feedback.parity index).role = .workspace)

/-- The same six query occurrences, two actual mask calls and every unitary child are charged. -/
lemma physicalScopedChain_classical_of_query_le
    (perQuery : Nat)
    (boundedQuery : ∀ index,
      let query := data.physicalScopedQuery wires roles services index
      ∀ path, operations query path ≤ perQuery)
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let code := data.physicalScopedChain wires roles services reflect
    ∀ path, operations code path ≤
      6 * perQuery + 2 * (2 * capacity + 5) :=
  data.scopedChildren_charge_le (services := services)
    (ResourcePool.weightedCount Resource.Event.classicalOperationWeight)
    (data.physicalScopedQuery wires roles services)
    (ResourcePool.weightedCount_add _)
    (fun body path => (StoredWordInput.pure_classical_weight body path).le)
    (2 * capacity + 5) perQuery
    (fun kind => Call.Sparse.Parameters.ClassicalResources.code_classical_le data.physical kind)
    boundedQuery reflect

private lemma query_operations (index : Fin 6) :
    let query := data.physicalScopedQuery wires roles services index
    ∀ path, operations query path ≤
      FixedInsertion.Word.selectedCeiling capacity lowWidth highRemaining := by
  intro query path
  exact (FixedInsertion.Word.selected_classical (services := services)
    (data.source.parameters index) data.physical.bank wires roles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within index) path).2

/-- Apply the selected bound to each of the six real physical occurrences. -/
lemma physicalScopedChain_classical_le
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let code := data.physicalScopedChain wires roles services reflect
    ∀ path, operations code path ≤
      6 * FixedInsertion.Word.selectedCeiling capacity lowWidth highRemaining +
        2 * (2 * capacity + 5) :=
  data.physicalScopedChain_classical_of_query_le (services := services)
    wires roles _ (query_operations data wires roles) reflect

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
