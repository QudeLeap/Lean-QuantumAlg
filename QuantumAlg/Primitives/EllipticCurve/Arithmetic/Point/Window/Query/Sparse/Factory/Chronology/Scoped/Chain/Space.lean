/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Composition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Storage
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds

/-! # One scratch bank shared by all six measured queries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Window.Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup.RuntimeTable

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace

variable {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

variable {capacity : Nat}

private def Fits (capacity : Nat) (c : Circuit (Call.Control.model services) ctx ctx) : Prop :=
  ∀ path, c.peakResidentSpace path ≤
      FixedInsertion.Word.selectedScratch capacity + ctx.residentSpace

private lemma concatenate {a b : Circuit (Call.Control.model services) ctx ctx}
    (first : Fits capacity a) (second : Fits capacity b) : Fits capacity (a.seq b) :=
  fun path => (Circuit.peakResidentSpace_seq a b path).le.trans
    (SpacePool.max_le (first path.1) (second path.2))

private lemma fixed (c : Circuit (Call.Control.model services) ctx ctx false) :
    Fits capacity (Circuit.embed (ContextEmbedding.identity ctx) c) := by
  intro path
  rw [Circuit.peakResidentSpace_embed]
  exact le_add_of_nonneg_left zero_le

variable {params : Arithmetic.Sparse.Parameters} {highRemaining lowWidth : Nat}
  {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ index, (data.feedback.parity index).role = .workspace)

private lemma query_fits (index : Fin 6) :
    Fits capacity (data.physicalScopedQuery wires roles services index) := by
  intro path
  exact FixedInsertion.Word.selected_peak (services := services)
    (data.source.parameters index) data.physical.bank wires roles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within index) path

/-- Measured queries are the only children of the physical chain that allocate storage. -/
lemma physicalScopedChain_peak
    (reflection : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let code := data.physicalScopedChain wires roles services reflection
    ∀ path, code.peakResidentSpace path ≤
      FixedInsertion.Word.selectedScratch capacity + ctx.residentSpace := by
  let children := data.scopedChainChildrenWith (data.physicalScopedQuery wires roles services)
    (data.physical.native reflection)
  exact children.circuit_of_seq (Fits capacity) concatenate (fixed _) (fixed _)
    (query_fits data wires roles) (fixed _) (fixed _) (fixed _) (fixed _) (fixed _)
    (fixed _) (fixed _) (fixed _)

end

end Window.Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
