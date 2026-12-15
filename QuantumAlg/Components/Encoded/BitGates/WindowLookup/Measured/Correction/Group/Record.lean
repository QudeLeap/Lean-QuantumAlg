/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Assembly
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Scope

/-! # Complete execution of the fixed shared-cell correction on the original register -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun index => (target.bit index).wire))

private abbrev groupTreeContext {localCtx : RuntimeCtx .quantum}
    (_ : ResultGroupTree oracles localCtx) : RuntimeCtx .quantum := localCtx

private def groupedPlacement (oracles : OracleModel) :
    ContextEmbedding
      (groupTreeContext (completeTree physical sameWires target output oracles distinct))
      (QuantumLayoutView.atomizedContext ctx) :=
  ContextEmbedding.alongPermutation
    (completeEntries physical sameWires target output distinct)

private def groupedViewedOperator (environment : oracles.Interpretation)
    (store : Store (QuantumLayoutView.atomizedContext ctx)) :
    UnitaryOperator (QuantumLayoutView.atomizedContext ctx).register :=
  let place := groupedPlacement physical sameWires target output distinct oracles
  let tree := completeTree physical sameWires target output oracles distinct
  Tree.liftSelectedOperator place (tree.operator environment (place.store store).1)

/-- The selected grouped X product on the original complete physical layout. -/
def resultGroupedOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  let view := QuantumLayoutView.atomize ctx
  roleViewOperator view (groupedViewedOperator physical sameWires target output distinct
    environment (view.store store))

/-- The actual per-cell outcomes choose the corresponding fixed paths in the original frame. -/
def resultGroupedPath (oracles : OracleModel) (services : ClassicalOracleModel)
    (store : Store ctx) :
    (resultGroupedCorrection physical sameWires target output oracles distinct services).Path :=
  let view := QuantumLayoutView.atomize ctx
  let place := groupedPlacement physical sameWires target output distinct oracles
  let tree := completeTree physical sameWires target output oracles distinct
  tree.path services (place.store (view.store store)).1

/-- The complete original Store, Reference and History see the selected grouped correction. -/
lemma resultGroupedCorrection_execute (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (resultGroupedCorrection physical sameWires target output oracles distinct services)
      (fun store => (store, resultGroupedPath physical sameWires target output distinct oracles
        services store))
      (resultGroupedOperator physical sameWires target output distinct environment.quantum)
      environment Reference state := by
  let view := QuantumLayoutView.atomize ctx
  let tree := completeTree physical sameWires target output oracles distinct
  let place := groupedPlacement physical sameWires target output distinct oracles
  let operator := groupedViewedOperator physical sameWires target output distinct
    environment.quantum
  let path (store : Store (QuantumLayoutView.atomizedContext ctx)) :=
    tree.path services (place.store store).1
  have embedded (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State (QuantumLayoutView.atomizedContext ctx) Ref (services.HiddenState × Past)) :=
    Tree.embed_selected_record place (tree.code services)
      (tree.operator environment.quantum) (tree.path services) environment
      (fun ref {_} _ prior => tree.execute_record services environment ref prior) Ref initial
  exact roleView_selected_record (allowAllocation := false) view (.embed place (tree.code services))
    operator path environment embedded Reference state

end

end QuantumAlg.EncodedBit.WindowLookup
