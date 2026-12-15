/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Pair.Query
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair.Bounds
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # The actual two-bank preparation issues neither a query nor a Toffoli gate -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

private def quietPairEvent {oracles : OracleModel} (quiet : QuietBankEvent oracles)
    (width : Nat) (services : ClassicalOracleModel) :
    Resource.Event (PairModel width oracles services) :=
  Resource.Event.serviceQuantumLeft (ClassicalOracleModel.ServiceJoin.leftEmpty services)
    (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model (quiet.inBank width)

private lemma preparePair_quiet_zero {outer viewed left right : RuntimeCtx .quantum}
    {width : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (view : OwnedLayoutView outer viewed) (placement : BankPlacement separate first second viewed)
    (borrowed : CInputRef viewed (.unsignedWord (width + 1))) (services : ClassicalOracleModel)
    (quiet : QuietBankEvent oracles)
    (path : (pairCode (oracles := oracles) view placement borrowed services).Path) :
    ResourcePool.count (quietPairEvent quiet width services)
      ((pairCode (oracles := oracles) view placement borrowed services).resourcePool path) = 0 := by
  exact (preparePair_event_count view placement borrowed services (quiet.inBank width) path).trans
    (twoBankPreparation_quiet_zero placement borrowed quiet path.1)

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum} (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)

private def zeroPreparationQuery {ctx : RuntimeCtx .quantum}
    (code : Circuit (geometry.model G) ctx ctx) : Prop :=
  ∀ path, ResourcePool.count (.oracle (model := geometry.model G) .ux)
    (code.resourcePool path) = 0

private lemma prepareOwned_quiet_zero (quiet : QuietBankEvent geometry.oracleModel) :
    ∀ path : (prepareOwned geometry G before after key owned order fits).Path,
      ResourcePool.count
        (quietPairEvent quiet geometry.orderWidth (ClassicalFiniteGroupOracle.model G))
        ((prepareOwned geometry G before after key owned order fits).resourcePool path) = 0 :=
  withCellsWithQuantumWiresFrom_property (model := geometry.model G)
    (Transport.id caller) rfl (prepareOwnedShapes geometry)
    (fun {inner} cells distinct lift separated same extension =>
      prepareOwnedBody geometry G before after key owned order fits (inner := inner)
        cells distinct lift separated same extension)
    (fun {_} _ _ code => ∀ path,
      ResourcePool.count
        (quietPairEvent quiet geometry.orderWidth (ClassicalFiniteGroupOracle.model G))
        (code.resourcePool path) = 0)
    (fun {_} _ _ _ _ _ _ bodyBound path => bodyBound path)
    (fun {inner} cells distinct lift separated same extension => by
      let front := ownedWorkspacePrefix extension ++ before
      let entry := openedEntry geometry before after key owned extension
      let opened := scopeOfPhases geometry front after key entry
      let work := allocateOpenedWorkspace geometry before after key owned cells distinct lift
        separated extension
      let placement := placePhaseBanks opened work.leftCells work.rightCells work.leftDistinct
        work.rightDistinct fits (leftQubits geometry front after key entry)
        (rightQubits geometry front after key entry) work.apart
      let borrowed := (lift.compose (viewTransport opened.view)).liftInput order
      intro path
      exact preparePair_quiet_zero (oracles := geometry.oracleModel) opened.view placement
        borrowed (ClassicalFiniteGroupOracle.model G) quiet path)

/-- The same lexical allocations and true parallel children use no charged quantum query. -/
lemma prepareOwned_query_zero :
    zeroPreparationQuery geometry G (prepareOwned geometry G before after key owned order fits) :=
  prepareOwned_quiet_zero geometry G before after key owned order fits (.query .ux)

/-- No Toffoli gate occurs in either paid branch of the physical preparation. -/
lemma prepareOwned_toffoli_zero :
    ∀ path : (prepareOwned geometry G before after key owned order fits).Path,
      ResourcePool.count (.gate (model := geometry.model G) .toffoli)
        ((prepareOwned geometry G before after key owned order fits).resourcePool path) = 0 :=
  prepareOwned_quiet_zero geometry G before after key owned order fits .toffoli

/-- The literal preparation's ambient group grant sits in an idle branch on every path. -/
lemma prepareOwned_classicalQuery_zero
    (coordinate : (ClassicalFiniteGroupOracle.model G).Coordinate) :
    ∀ path : (prepareOwned geometry G before after key owned order fits).Path,
      ResourcePool.count (.classicalQuery (model := geometry.model G) coordinate)
        ((prepareOwned geometry G before after key owned order fits).resourcePool path) = 0 :=
  withCellsWithQuantumWiresFrom_property (model := geometry.model G)
    (Transport.id caller) rfl (prepareOwnedShapes geometry)
    (fun {inner} cells distinct lift separated same extension =>
      prepareOwnedBody geometry G before after key owned order fits (inner := inner)
        cells distinct lift separated same extension)
    (fun {_} _ _ code => ∀ path, ResourcePool.count
      (.classicalQuery (model := geometry.model G) coordinate)
      (code.resourcePool path) = 0)
    (fun {_} _ _ _ _ _ _ bodyBound path => bodyBound path)
    (fun {inner} cells distinct lift separated same extension => by
      let front := ownedWorkspacePrefix extension ++ before
      let entry := openedEntry geometry before after key owned extension
      let opened := scopeOfPhases geometry front after key entry
      let work := allocateOpenedWorkspace geometry before after key owned cells distinct lift
        separated extension
      let placement := placePhaseBanks opened work.leftCells work.rightCells work.leftDistinct
        work.rightDistinct fits (leftQubits geometry front after key entry)
        (rightQubits geometry front after key entry) work.apart
      let borrowed := (lift.compose (viewTransport opened.view)).liftInput order
      let child := twoBankPreparation (oracles := geometry.oracleModel) placement borrowed
      intro path
      exact keepService_classicalQuery_zero (allowAllocation := false)
        (ClassicalFiniteGroupOracle.model G) child coordinate path)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
