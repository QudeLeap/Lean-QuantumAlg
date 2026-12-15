/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical.Retained

/-! # The literal chronological sparse window's full recorded-block law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev FullNestedBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first second third : Circuit model ctx ctx) (Reference : Register) (History : Type) :=
  (Store ctx × (model.HiddenState × (((History × first.Path) × second.Path) × third.Path))) →
    HilbertOperator (ctx.register.prod Reference)

private lemma matrix_on_actual_path {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first second third : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (predicted : FullNestedBlocks first second third Reference History)
    (blocks : ∀ record,
      (((first.seq (second.seq third)).execute environment Reference state).block
        (threeStepRecordEquiv record)).matrix = predicted record) :
    (fun result => (((first.seq (second.seq third)).execute environment Reference state).block
      result).matrix) = fun result => predicted (threeStepRecordEquiv.symm result) := by
  funext result
  simpa only [Equiv.apply_symm_apply] using blocks (threeStepRecordEquiv.symm result)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (index : Sampling.WindowIndex (scalarWidth + 4))

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State (chronologicalRetainedContext base capacity scalarWidth empty) Reference
    (services.HiddenState × History))
  {curve : CurveSpec capacity} {count : Nat} {Branch : Type}

private abbrev ChronologicalSeedRecord :=
  BankScopeProgramData.BankResetSeedRecord
    (chronologicalRetainedBank base capacity scalarWidth empty params within odd nontrivial index)
    (chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index)
    (chronologicalScratch base capacity scalarWidth empty) services (History := History)

private abbrev ChronologicalSeedBasis :=
  BankScopeProgramData.BankWindowBasis
    (outer := chronologicalRetainedContext base capacity scalarWidth empty)
    (capacity := capacity) (highRemaining := index.queryHighRemaining capacity)
    (lowWidth := index.queryLowWidth capacity) Reference

variable
  (labels : ChronologicalSeedRecord base capacity scalarWidth empty params within odd nontrivial
    index services (History := History) →
      ChronologicalSeedBasis base capacity scalarWidth empty index Reference →
        FixedWindowColumnMathData curve count Branch)
  (selected : ChronologicalSeedRecord base capacity scalarWidth empty params within odd nontrivial
    index services (History := History) →
      ChronologicalSeedBasis base capacity scalarWidth empty index Reference → Prop)

private abbrev chronologicalNestedPrediction :=
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let reset := chronologicalReset base capacity scalarWidth empty params within odd nontrivial
    index services
  let predicted := completedActualBankMatrices bank services environment Reference
    (reset.execute environment Reference state) labels selected
  BankScopeProgramData.inverseReadoutMatrices (services := services) (Reference := Reference)
    ports predicted

private lemma chronological_window_full_blocks
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (support : (chronologicalRetainedBank base capacity scalarWidth empty params within odd
      nontrivial index).NativeWindowNumericalSupport
        (chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index)
        (chronologicalScratch base capacity scalarWidth empty) services environment Reference
        state labels selected) :
    let code := chronologicalWindowCode base capacity scalarWidth empty params within odd
      nontrivial services index
    (fun result => ((code.execute environment Reference state).block result).matrix) =
      fun result => chronologicalNestedPrediction base capacity scalarWidth empty params within odd
        nontrivial index services environment Reference state labels selected
          (threeStepRecordEquiv.symm result) := by
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let scratch := chronologicalScratch base capacity scalarWidth empty
  let reset := chronologicalReset base capacity scalarWidth empty params within odd nontrivial
    index services
  let inverse := chronologicalInverse base capacity scalarWidth empty params within odd
    nontrivial index services
  let prediction := chronologicalNestedPrediction base capacity scalarWidth empty params within
    odd nontrivial index services environment Reference state labels selected
  have matrix := bank.retained_bank_window_matrix ports scratch services environment Reference
    state labels selected sameModulus support
  exact matrix_on_actual_path reset (bank.commonCode services) inverse environment Reference state
    prediction matrix

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
