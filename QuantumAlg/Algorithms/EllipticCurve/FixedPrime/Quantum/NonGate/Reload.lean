/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Resources.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped

/-! # Decision, reload and terminal accounting for a retained verification bank -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.NonGate

noncomputable section

open Boundary Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass
open Arithmetic.Point.Window.Query.Sparse.Source Arithmetic.Point.Window.Factory
open Arithmetic.Point.Window.Sampling.Recovery
open AlgorithmGate (NonGateBound)

lemma decision_bound (base : RuntimeCtx .quantum) {width scalar : Nat}
    (services : ClassicalOracleModel) (count : Nat)
    (record : CInputRef base (Input.shape width scalar)) :
    NonGateBound (SmallOrder.Preparation.code (model := StoredWordInput.model services)
      count record) (SmallOrder.Preparation.envelope (StoredWordInput.model services)
        width scalar count) :=
  NonGateBound.of_pool (ops := BitWord.model) (services := services)
    (first := SmallOrder.Preparation.code (model := StoredWordInput.model services) count record)
    (a := SmallOrder.Preparation.envelope (StoredWordInput.model services) width scalar count)
    (SmallOrder.Preparation.code_pool_le (model := StoredWordInput.model services)
      (ctx := base) (width := width) (capacity := scalar) count record)

def terminal (w s : Nat) : ResourcePool (StoredWordInput.model .empty) :=
  ResourcePool.scale (Arithmetic.Point.Window.encoding w).width (oneScopedResetPool .empty) +
    checkedOutputPool (s + 4)

private lemma reset_bound {ctx : RuntimeCtx .quantum} {count systems : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (width : ctx.systemCount = systems) :
    NonGateBound (fullBankReset physical same result .empty)
      (ResourcePool.scale systems (oneScopedResetPool .empty)) := by
  rw [← width]
  exact NonGateBound.of_pool (first := fullBankReset physical same result .empty)
    (full_reset_pool_bound physical same result .empty)

lemma terminal_bound (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = []) :
    NonGateBound
      ((fullBankReset (Arithmetic.Point.Window.Factory.Prepared.layout w)
        (retryPhysicalWires base w s empty)
        (retryResetResult base w s empty) .empty).seq
        (packCheckedOutput .empty (retryVerification base w s empty))) (terminal w s) :=
  (reset_bound (Arithmetic.Point.Window.Factory.Prepared.layout w)
    (retryPhysicalWires base w s empty) (retryResetResult base w s empty)
    (Boundary.retry_systemCount base w s empty)).seq
    (checked_output_bound (retryVerification base w s empty))

/-- No loaded gate is presumed to occur on an identity branch. Both fit the same allowance. -/
def reloadPool (width scalarWidth count : Nat) :
    ResourcePool (StoredWordInput.model .empty) :=
  OffsetPoint.Runtime.envelope (StoredWordInput.model .empty) width scalarWidth +
    (ResourcePool.scale count (oneScopedResetPool .empty) +
      loaderEventPool .empty (width + width) (width + width))

private lemma bounded_loader {ctx : RuntimeCtx .quantum}
    (load : Circuit (StoredWordInput.model .empty) ctx ctx) (count : Nat)
    (actual : ∀ path, ∃ used ≤ count,
      load.resourcePool path = loaderEventPool .empty count used) :
    NonGateBound load (loaderEventPool .empty count count) := by
  apply NonGateBound.of_pool
  intro path
  obtain ⟨used, bounded, pool⟩ := actual path
  exact pool.trans_le (loader_selected_le count used bounded)

private lemma restart_ledger {ctx : RuntimeCtx .quantum}
    (draw reset load : Circuit (StoredWordInput.model .empty) ctx ctx)
    (opening erase : ResourcePool (StoredWordInput.model .empty)) (count : Nat)
    (paid : ∀ path, draw.resourcePool path ≤ opening)
    (cleared : ∀ path, reset.resourcePool path ≤ erase)
    (copies : ∀ path, ∃ used ≤ count,
      load.resourcePool path = loaderEventPool .empty count used) :
    NonGateBound (draw.seq (reset.seq load))
      (opening + (erase + loaderEventPool .empty count count)) :=
  (NonGateBound.of_pool (first := draw) paid).seq
    ((NonGateBound.of_pool (first := reset) cleared).seq (bounded_loader load count copies))

section Restart

variable {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat} (bank : OwnedBank ctx)
  (physical : QubitLayout (Arithmetic.Point.Window.encoding width).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (width + width) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Arithmetic.Point.Window.Initialization.word width).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape width scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape width)) (result : CWriteRef ctx (.finite 2))

private lemma restart_load_count :
    let load := Arithmetic.Point.Window.Initialization.Stored.code bank physical positions
      placement (restartX raw) (restartY raw) .empty
    ∀ path, ∃ used ≤ Nat.add width width,
      load.resourcePool path = loaderEventPool .empty (Nat.add width width) used :=
  Gate.ClassicalMask.WordPair.code_resourcePool bank physical
    (Arithmetic.Point.Window.Initialization.word width) positions placement
    (restartX raw) (restartY raw) .empty

private lemma restart_bound :
    NonGateBound (restartSameBank bank physical same positions placement input raw result .empty)
      (reloadPool width scalarWidth ctx.systemCount) := by
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model .empty) input raw
  let reset := fullBankReset physical same result .empty
  let load := Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) .empty
  exact restart_ledger draw reset load
    (OffsetPoint.Runtime.envelope (StoredWordInput.model .empty) width scalarWidth)
    (ResourcePool.scale ctx.systemCount (oneScopedResetPool .empty)) (Nat.add width width)
    (OffsetPoint.Runtime.into_pool_le (model := StoredWordInput.model .empty) input raw)
    (full_reset_pool_bound physical same result .empty)
    (restart_load_count bank physical positions placement raw)

end Restart

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (input : CInputRef base (Input.shape w s))

lemma reload_bound :
    NonGateBound (retryLoad base w s empty .empty input)
      (reloadPool w s (Arithmetic.Point.Window.encoding w).width) := by
  rw [← retry_systemCount base w s empty]
  let bank := retryOwnedBank base w s empty
  let physical := Arithmetic.Point.Window.Factory.Prepared.layout w
  let bankEq := (retryOwnedBank_layout base w s empty).symm
  exact restart_bound bank physical (retryPhysicalWires base w s empty)
    (@retry_load_positions _ w bank physical bankEq)
    (@retry_load_placement _ w bank physical bankEq)
    (retryBorrowedInput base w s empty input) (retryRawWrite base w s empty)
    (retryResetResult base w s empty)

variable (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (reflection : Arithmetic.Point.Window.WindowReflection w)
  {pool : ResourcePool (StoredWordInput.model .empty)}

/-- Every pending branch is paid. The accepted branch leaves the original record untouched. -/
lemma pending_bound
    (windows : NonGateBound (scopedLaterWindows base w s empty params within odd nontrivial
      .empty reflection) pool) :
    NonGateBound (scopedLaterRound base w s empty params within odd nontrivial
      .empty reflection input)
      (reloadPool w s (Arithmetic.Point.Window.encoding w).width + (pool + checkerPool w s)) := by
  let paid := scopedPaidRetry base w s empty params within odd nontrivial .empty reflection input
  have bound : NonGateBound paid
      (reloadPool w s (Arithmetic.Point.Window.encoding w).width + (pool + checkerPool w s)) :=
    (reload_bound base w s empty input).seq
      (windows.seq (later_checker_bound base empty input))
  intro event valid path
  change Unit ⊕ paid.Path at path
  cases path with
  | inl skipped => exact Nat.zero_le _
  | inr next => exact bound event valid next

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.NonGate
