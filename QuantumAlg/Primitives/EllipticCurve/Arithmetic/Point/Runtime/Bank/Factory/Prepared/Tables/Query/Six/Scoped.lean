/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Division.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage.SplitTargets
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Queries.SameIndex
import all QuantumAlg.Core.Execution.Instrument.Comparison.History.Embedded
import all QuantumAlg.Core.Execution.Instrument.Comparison.Workspace.Frame

/-! # Store-selected runtime queries at the exact existing allocation sites -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

open Execution ClassicalWorkspace EncodedBit
open Window.Sampling.Storage.Frame RuntimeQuery.DivisionParameters

noncomputable section

variable {ctx inner : RuntimeCtx .quantum} {w : Nat}
  (services : ClassicalOracleModel) (ports : DivisionPorts ctx w)
  (original : OwnedBank ctx)
  (same : (Initialization.windowLayout w).toQuantum.wires = original.layout.wires)
  (allocation : QuantumAllocationFrame ctx ctx inner
    (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth)))

private def scopedRuntimeSixQueryAt (occurrence : Fin 6) :
    Circuit (StoredWordInput.model services) inner inner :=
  let query := divisionCellsQueryData ports allocation
  let bank := original.underPrefix allocation.extension
  scopedRuntimeQuery (services := services) query bank same occurrence
    (ofCells_split_parityRole allocation.cells allocation.distinct)
    (ofCells_split_query_output_outside_mask allocation.cells allocation.distinct (Nat.le_succ w))

private lemma scoped_runtime_six_query_same_store
    (environment : (StoredWordInput.model services).Environment) (occurrence : Fin 6) :
    Circuit.SameOutcomes environment
      (left := scopedRuntimeSixQueryAt services ports original same allocation occurrence)
      (right := runtimeSixQueryAt services (divisionCellsQueryData ports allocation) occurrence)
      (fun _ => ()) (fun _ => ()) :=
  Circuit.SameOutcomes.embedRightStore environment
    (scoped_runtime_query_same_store (divisionCellsQueryData ports allocation)
      (original.underPrefix allocation.extension) same occurrence
      (ofCells_split_parityRole allocation.cells allocation.distinct)
      (ofCells_split_query_output_outside_mask allocation.cells allocation.distinct (Nat.le_succ w))
      environment)

variable (scratch : CWriteRef ctx .bit)

private def scopedRuntimeSixAllocated :
    Circuit (StoredWordInput.model services) inner inner :=
  let query := divisionCellsQueryData ports allocation
  let physical := query.divisionParameters (divisionCellsPhysicalData ports allocation)
  (runtimeSixChildrenWith services query physical
    (original.underPrefix allocation.extension) same (allocation.transport.liftWrite scratch)
    (scopedRuntimeSixQueryAt services ports original same allocation)).circuit

private lemma scoped_runtime_six_allocated_same_store
    (environment : (StoredWordInput.model services).Environment) :
    Circuit.SameOutcomes environment
      (left := scopedRuntimeSixAllocated services ports original same allocation scratch)
      (right := runtimeSixQueryAllocated services ports original same scratch allocation)
      (fun _ => ()) (fun _ => ()) := by
  let query := divisionCellsQueryData ports allocation
  let physical := query.divisionParameters (divisionCellsPhysicalData ports allocation)
  let children := runtimeSixQueryChildren services query physical
    (original.underPrefix allocation.extension) same (allocation.transport.liftWrite scratch)
  exact Chain.Program.Children.replaceQueries_sameStore children
    (scopedRuntimeSixQueryAt services ports original same allocation) environment
    (scoped_runtime_six_query_same_store services ports original same allocation environment)

omit allocation in
private def scopedRuntimeSixFeedback :
    Circuit (StoredWordInput.model services) ctx ctx :=
  withCellsWithQuantumWires (model := StoredWordInput.model services) ctx
    (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))
    (fun cells distinct lift separated wires extension =>
      scopedRuntimeSixAllocated services ports original same
        ⟨cells, distinct, lift, separated, wires, extension⟩ scratch)

omit allocation in
private lemma scoped_runtime_six_feedback_same_store
    (environment : (StoredWordInput.model services).Environment) :
    Circuit.SameOutcomes environment
      (left := scopedRuntimeSixFeedback services ports original same scratch)
      (right := runtimeSixQueryFeedback services ports original same scratch)
      (fun _ => ()) (fun _ => ()) :=
  withQuantumAllocationFrame_sameStore (model := StoredWordInput.model services) (ctx := ctx)
    environment (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))
    (fun frame => scopedRuntimeSixAllocated services ports original same frame scratch)
    (runtimeSixQueryAllocated services ports original same scratch)
    (fun frame =>
      scoped_runtime_six_allocated_same_store services ports original same frame scratch
        environment)

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
