/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Pack
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Zero
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells.Laws

/-! # Actual physical zero on each exit from a checked retry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

variable {base ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {Reference : Register} {History : Type} [Fintype History]
  (environment : (StoredWordInput.model services).Environment)

private lemma reserve_zero (count : Nat)
    (state : State ctx Reference (services.HiddenState × History))
    (seeded : BasisSeeded.Holds (zeroBank ctx) state) :
    let cells := MeasurementCells.allocate (model := StoredWordInput.model services) ctx 2 count
    BasisSeeded.Holds (zeroBank (MeasurementCells.context ctx 2 count))
      (cells.execute environment Reference state) := by
  have transported : MeasurementCells.basisEquiv ctx 2 count (zeroBank ctx) =
      zeroBank (MeasurementCells.context ctx 2 count) := by
    funext wire
    obtain ⟨prior, rfl⟩ := (MeasurementCells.wireEquiv ctx 2 count).surjective wire
    apply Fin.ext
    exact MeasurementCells.basisEquiv_value ctx 2 count (zeroBank ctx) prior
  dsimp only
  rw [← transported]
  exact MeasurementCells.allocate_seeded (model := StoredWordInput.model services) ctx 2 count
    environment _ state seeded

private lemma retain_zeros (shapes : List CShape)
    (state : State ctx Reference (services.HiddenState × History))
    (seeded : BasisSeeded.Holds (zeroBank ctx) state) :
    let cells := RetainedCells.allocate (model := StoredWordInput.model services) ctx shapes
    BasisSeeded.Holds (zeroBank (RetainedCells.context ctx shapes))
      (cells.execute environment Reference state) := by
  induction shapes with
  | nil =>
    exact BasisSeeded.mapHistory (zeroBank ctx) state.skip
      (BasisSeeded.mapHistory _ state seeded (fun history => (history, ())))
      (fun record => (record.1.1, (record.1.2, record.2)))
  | cons shape tail ih =>
    let prior := RetainedCells.context ctx tail
    let body := RetainedCells.allocate (model := StoredWordInput.model services) ctx tail
    let last := Circuit.retain (model := StoredWordInput.model services) prior
      prior.canonicalFreshKey shape prior.canonicalFreshKey_fresh
    exact BasisSeeded.seq body last environment _ state
      (BasisSeeded.retain environment (zeroBank prior) _ ih
        prior.canonicalFreshKey shape prior.canonicalFreshKey_fresh)

private lemma transfer_zero {width : Nat}
    (input : CInputRef ctx (.option (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (state : State ctx Reference (services.HiddenState × History))
    (seeded : BasisSeeded.Holds (zeroBank ctx) state) :
    BasisSeeded.Holds (zeroBank ctx)
      ((SmallOrder.Output.transfer (model := StoredWordInput.model services) input output).execute
        environment Reference state) := by
  obtain ⟨step, record, _⟩ := SmallOrder.Output.transfer_record input output environment
  rw [record]
  exact BasisSeeded.mapStore _ state seeded (fun store => (step store).1)
    (fun entry => (entry.2.1, (entry.2.2, (step entry.1).2)))

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma output_cell_zero (s : Nat)
    (code : Circuit (StoredWordInput.model services) base ctx)
    (state : State base Reference (services.HiddenState × History))
    (seeded : BasisSeeded.Holds (zeroBank ctx) (code.execute environment Reference state)) :
    BasisSeeded.Holds (zeroBank (retryOutputContext ctx s))
      ((code.seq (retainRetryOutput services ctx s)).execute environment Reference state) :=
  BasisSeeded.seq code (retainRetryOutput services ctx s) environment
    (zeroBank (retryOutputContext ctx s)) state
    (BasisSeeded.retain environment (zeroBank ctx) _ seeded ctx.canonicalFreshKey
      (retryOutputShape s) ctx.canonicalFreshKey_fresh)

private lemma prepared_zero (w s : Nat)
    (bank : Circuit (StoredWordInput.model services) base ctx)
    (state : State base Reference (services.HiddenState × History))
    (prepared : BasisSeeded.Holds (zeroBank ctx) (bank.execute environment Reference state)) :
    let count := 2 * (s + 4) + 1
    let retained := retainedResults ctx s
    let live := retainedAttempts ctx w s
    let reserve := MeasurementCells.allocate (model := StoredWordInput.model services) ctx 2 count
    let checks := RetainedCells.allocate (model := StoredWordInput.model services) retained
      (verificationShapes w s)
    let final := retainRetryOutput services live s
    let steps := ((bank.seq reserve).seq checks).seq final
    BasisSeeded.Holds (zeroBank (retryOutputContext live s))
      (steps.execute environment Reference state) := by
  let count := 2 * (s + 4) + 1
  let retained := retainedResults ctx s
  let live := retainedAttempts ctx w s
  let reserve := MeasurementCells.allocate (model := StoredWordInput.model services) ctx 2 count
  let checks := RetainedCells.allocate (model := StoredWordInput.model services) retained
    (verificationShapes w s)
  have first := BasisSeeded.seq bank reserve environment (zeroBank retained) state
    (reserve_zero environment count _ prepared)
  have second := BasisSeeded.seq (bank.seq reserve) checks environment (zeroBank live) state
    (retain_zeros environment (verificationShapes w s) _ first)
  exact output_cell_zero environment s ((bank.seq reserve).seq checks) state second

private lemma checked_small_zero (w s : Nat)
    (bank : Circuit (StoredWordInput.model services) base ctx)
    (transport : ClassicalWorkspace.Transport base ctx)
    (answer : CInputRef base (retryOutputShape s))
    (state : State base Reference (services.HiddenState × History))
    (prepared : BasisSeeded.Holds (zeroBank ctx) (bank.execute environment Reference state)) :
    let code := checkedSmallTail w s bank transport answer
    let final := retryOutputContext (retainedAttempts ctx w s) s
    BasisSeeded.Holds (zeroBank final) (code.execute environment Reference state) := by
  let count := 2 * (s + 4) + 1
  let retained := retainedResults ctx s
  let live := retainedAttempts ctx w s
  let reserve := MeasurementCells.allocate (model := StoredWordInput.model services) ctx 2 count
  let checks := RetainedCells.allocate (model := StoredWordInput.model services) retained
    (verificationShapes w s)
  let final := retainRetryOutput services live s
  have third := prepared_zero environment w s bank state prepared
  let kept := MeasurementCells.liftInput 2 (transport.liftInput answer) count
  let saved := (verificationTransport retained w s).liftInput kept
  let read := saved.underRetained live.canonicalFreshKey (retryOutputShape s)
    live.canonicalFreshKey_fresh
  let out := retryOutputRef live s
  let copy := SmallOrder.Output.transfer (model := StoredWordInput.model services) read out
  exact BasisSeeded.seq (((bank.seq reserve).seq checks).seq final) copy environment
    (zeroBank (retryOutputContext live s)) state (transfer_zero environment read out _ third)

private lemma checked_positive_zero {w s count : Nat}
    (first : Circuit (StoredWordInput.model services) base ctx)
    (pending : Circuit (StoredWordInput.model services) ctx ctx)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (ports : VerificationPorts ctx w s)
    (later : Nat) (state : State base Reference (services.HiddenState × History)) :
    let run := checkedPositive first pending physical same result ports later
    BasisSeeded.Holds (zeroBank (retryOutputContext ctx s))
      (run.code.execute environment Reference state) := by
  let accepted := CInputRef.storage ports.accepted.toCStorageRef
  let attempts := first.seq (Circuit.forRange later (fun _ =>
    .ifBit accepted (.id _) pending))
  let reset := fullBankReset physical same result services
  let pack := packCheckedOutput services ports
  let seed := zeroBank (retryOutputContext ctx s)
  exact BasisSeeded.seq attempts (reset.seq pack) environment seed state
    (BasisSeeded.seq reset pack environment seed (attempts.execute environment Reference state)
      (checkedPack_seeded ports environment _
        (fullBankReset_seeded physical same result environment _)))

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
