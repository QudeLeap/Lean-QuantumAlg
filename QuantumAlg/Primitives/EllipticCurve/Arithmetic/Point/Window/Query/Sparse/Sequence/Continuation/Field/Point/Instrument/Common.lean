/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Blocks

/-! # Actual suffix-to-common history transport of complete density fibers

The original Seed, digit Hadamards, six queries, whole resets and native paths
are carried by actual circuit reassociation and the existing common bijection.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source
/-- A full-history bijection and its inverse preserve the actual weighted state. -/
private lemma pointCommonHistoryRoundtrip {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Old New : Type} [Fintype Old] [Fintype New]
    (back : New ≃ Old) (after : State ctx Reference New) :
    (after.mapHistory back).mapHistory back.symm = after := by
  have labels : back.symm ∘ back = _root_.id := by
    funext history
    exact back.symm_apply_apply history
  rw [State.mapHistory_comp, labels]
  exact Circuit.OperationalEquiv.mapHistory_id after

/-- Invert a bijective relabeling of the complete retained actual state. -/
private lemma pointCommonHistoryReverse {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Old New : Type} [Fintype Old] [Fintype New]
    (back : New ≃ Old) {before : State ctx Reference Old} {after : State ctx Reference New}
    (same : before = after.mapHistory back) :
    after = before.mapHistory back.symm := by
  have carried := congrArg
    (fun output : State ctx Reference Old => output.mapHistory back.symm) same
  exact (carried.trans (pointCommonHistoryRoundtrip back after)).symm

/-- Compose actual full-history state maps using their actual function composition. -/
private lemma pointCommonHistoryChain {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Old Middle Last : Type} [Fintype Old] [Fintype Middle] [Fintype Last]
    (firstMap : Middle → Old) (secondMap : Last → Middle) (composedMap : Last → Old)
    (maps : firstMap ∘ secondMap = composedMap)
    {before : State ctx Reference Old} {middle : State ctx Reference Middle}
    {after : State ctx Reference Last}
    (first : before = middle.mapHistory firstMap)
    (second : middle = after.mapHistory secondMap) :
    before = after.mapHistory composedMap := by
  have carried := congrArg (fun output : State ctx Reference Middle =>
    output.mapHistory firstMap) second
  have flattened := State.mapHistory_comp after secondMap firstMap
  have composed := congrArg (fun labels : Last → Old => after.mapHistory labels) maps
  exact first.trans (carried.trans (flattened.trans composed))

/-- Associate three unchanged actual sections, then transport their full target history. -/
private lemma pointCommonAssociatedExecute {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (a b c target : Circuit (Call.Control.model services) ctx ctx false)
    (paths : ((a.seq b).seq c).Path ≃ target.Path)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (same : ((a.seq b).seq c).execute environment Reference state =
      (target.execute environment Reference state).mapHistory
        (WindowProgramData.transportHistory paths)) :
    (a.seq (b.seq c)).execute environment Reference state =
      (target.execute environment Reference state).mapHistory
        (WindowProgramData.transportHistory
          ((Circuit.seqAssocOperationalEquiv a b c).path.symm.trans paths)) := by
  let assoc := Circuit.seqAssocOperationalEquiv a b c
  have forward := Circuit.seqAssoc_execute a b c environment Reference state
  have first := pointCommonHistoryReverse (ctx := ctx) (Reference := Reference)
    (WindowProgramData.historyBack (Hidden := (Call.Control.model services).HiddenState)
      (History := History) assoc.path) forward
  have joined := pointCommonHistoryChain (ctx := ctx) (Reference := Reference)
    (WindowProgramData.transportHistory (Hidden := (Call.Control.model services).HiddenState)
      (Old := History) assoc.path.symm)
    (WindowProgramData.transportHistory paths)
    (WindowProgramData.transportHistory (assoc.path.symm.trans paths))
    (WindowProgramData.transportHistory_comp
      (Hidden := (Call.Control.model services).HiddenState) (Old := History)
      assoc.path.symm paths) first same
  dsimp only [assoc] at joined ⊢
  with_reducible_and_instances exact joined

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : Nat.le (Nat.add highRemaining lowWidth) 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- The true suffix association is followed by the original full common-path equivalence. -/
private def pointWindowSuffixCommonPaths :=
  ((Circuit.seqAssocOperationalEquiv
    (Seed.code (services := services) data.physical)
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (Sequence.digitH data.source.sameWires data.source.stream
        (Nat.add data.source.highRemaining data.source.lowWidth) data.source.bounded))
    (data.completePointCode (services := services))).path.symm).trans
      (data.seededPointPaths (services := services))

/-- Reindex a supplied actual suffix matrix family through the complete common history. -/
private def pointWindowCommonMatrices (Reference : Register) (History : Type)
    (blocks : ((Store ctx × (services.HiddenState ×
      (History × ((Seed.code (services := services) data.physical).seq
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false)
        (Sequence.digitH data.source.sameWires data.source.stream
          (Nat.add data.source.highRemaining data.source.lowWidth) data.source.bounded)).seq
        (data.completePointCode (services := services)))).Path))) →
      HilbertOperator (ctx.register.prod Reference))) :
    (Store ctx × (services.HiddenState ×
      (History × (data.commonChainCode (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) := by
  intro returned
  exact blocks
    (returned.1, WindowProgramData.historyBack (Hidden := services.HiddenState)
      (History := History) (pointWindowSuffixCommonPaths data (services := services)) returned.2)

variable (environment : (Call.Control.model services).Environment) (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : State ctx Reference (services.HiddenState × History))

/-- The actual original Seed/H suffix executes as the same complete common Chain. -/
private lemma point_window_suffix_common_execute :
    ((Seed.code (services := services) data.physical).seq
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false)
        (Sequence.digitH data.source.sameWires data.source.stream
          (Nat.add data.source.highRemaining data.source.lowWidth) data.source.bounded)).seq
        (data.completePointCode (services := services)))).execute
      environment Reference state =
      ((data.commonChainCode (services := services)).execute environment Reference state).mapHistory
        (WindowProgramData.transportHistory
          (pointWindowSuffixCommonPaths data (services := services))) := by
  let a := Seed.code (services := services) data.physical
  let b := Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
    (allowAllocation := false)
    (Sequence.digitH data.source.sameWires data.source.stream
      (Nat.add data.source.highRemaining data.source.lowWidth) data.source.bounded)
  let c := data.completePointCode (services := services)
  exact @pointCommonAssociatedExecute ctx services a b c
    (data.commonChainCode (services := services))
    (data.seededPointPaths (services := services)) environment Reference History historyFinite
    state (data.seeded_point_common_execute environment Reference state)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
