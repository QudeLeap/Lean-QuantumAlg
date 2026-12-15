/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored.Support

/-! # The real coordinate load uses the zero established by that same measured restart -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma zeroBank_matches_loader {ctx : RuntimeCtx .quantum} {w : Nat}
    (physical : QubitLayout (encoding w).width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    Initialization.Stored.basis physical same (Initialization.zeroRaw w) = zeroBank ctx := by
  unfold Initialization.Stored.basis
  rw [Initialization.zeroRaw_basis_at]
  funext wire
  obtain ⟨index, rfl⟩ :=
    (positionsOfEqualWires physical.toQuantum ctx.quantumLayout same).surjective wire
  apply Fin.ext
  exact basisOfEqualWires_value physical.toQuantum ctx.quantumLayout same (fun _ => 0) index

private lemma supported_diagonal_mapHistory {ctx : RuntimeCtx .quantum} {R : Register}
    {H K : Type} [Fintype H] [Fintype K] (state : State ctx R H) (move : H → K)
    (expected : Store ctx → ctx.register.Index)
    (blocks : ∀ entry row (reference : R.Index), row ≠ expected entry.1 →
      (state.block entry).matrix (row, reference) (row, reference) = 0)
    (entry : Store ctx × K) (row : ctx.register.Index) (reference : R.Index)
    (outside : row ≠ expected entry.1) :
    ((state.mapHistory move).block entry).matrix (row, reference) (row, reference) = 0 := by
  change ((state.mapClassical (fun old => (old.1, move old.2))).block entry).matrix
    (row, reference) (row, reference) = 0
  apply ExecutionState.mapClassical_zero_of_fiber
  intro original chosen
  exact blocks original row reference
    (fun equal => outside (equal.trans (congrArg expected (congrArg Prod.fst chosen))))

private lemma sequence_diagonal {ctx : RuntimeCtx .quantum} {R : Register}
    {services : ClassicalOracleModel} {H : Type} [Fintype H]
    (env : (StoredWordInput.model services).Environment)
    (first second : Circuit (StoredWordInput.model services) ctx ctx)
    (state : State ctx R (services.HiddenState × H))
    (expected : Store ctx → ctx.register.Index)
    (support : let intermediate := first.execute env R state
      let output := second.execute env R intermediate
      ∀ entry row (reference : R.Index), row ≠ expected entry.1 →
        (output.block entry).matrix (row, reference) (row, reference) = 0) :
    let output := (first.seq second).execute env R state
    ∀ entry row (reference : R.Index), row ≠ expected entry.1 →
      (output.block entry).matrix (row, reference) (row, reference) = 0 := by
  dsimp only at support ⊢
  rw [Circuit.execute_seq]
  exact supported_diagonal_mapHistory _ _ expected support

variable {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
  {services : ClassicalOracleModel}
  (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (w + w) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (resetResult : CWriteRef ctx (.finite 2))
  (environment : (StoredWordInput.model services).Environment) {R : Register}
  {H : Type} [Fintype H] (state : State ctx R (services.HiddenState × H))

private abbrev expectedRestartBasis :=
  Initialization.Stored.loadedBasis physical same (restartX raw) (restartY raw)

private abbrev RestartSupport {H : Type} [Fintype H]
    (output : State ctx R (services.HiddenState × H)) : Prop :=
  ∀ entry row (reference : R.Index), row ≠ expectedRestartBasis physical same raw entry.1 →
    (output.block entry).matrix (row, reference) (row, reference) = 0

private lemma restart_reset_load_diagonal
    (drawn : State ctx R (services.HiddenState × H)) :
    RestartSupport physical same raw
      (((fullBankReset physical same resetResult services).seq
        (Initialization.Stored.code bank physical positions placement
          (restartX raw) (restartY raw) services)).execute environment R drawn) := by
  let reset := fullBankReset physical same resetResult services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  let cleared := reset.execute environment R drawn
  have zero : BasisSeeded.Holds (zeroBank ctx) cleared :=
    fullBankReset_seeded physical same resetResult environment drawn
  have initialized : BasisSeeded.Holds
      (Initialization.Stored.basis physical same (Initialization.zeroRaw w)) cleared :=
    (zeroBank_matches_loader physical same).symm ▸ zero
  have follows : RestartSupport physical same raw (load.execute environment R cleared) :=
    Initialization.Stored.code_loaded_diagonal physical same bank positions placement
      (restartX raw) (restartY raw) services environment R cleared initialized
  exact sequence_diagonal environment reset load drawn (expectedRestartBasis physical same raw)
    follows

/-- On every returned Store/History/Reference block the actual restart loads the new raw point. -/
private lemma restartSameBank_loaded_diagonal :
    RestartSupport physical same raw
      ((restartSameBank bank physical same positions placement input raw resetResult
        services).execute environment R state) := by
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same resetResult services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  have follows := restart_reset_load_diagonal bank physical same positions placement raw
    resetResult environment (draw.execute environment R state)
  unfold restartSameBank
  exact sequence_diagonal environment draw (reset.seq load) state
    (expectedRestartBasis physical same raw) follows

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
