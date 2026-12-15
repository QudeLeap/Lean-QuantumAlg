/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Hadamard.Preparation.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Seed
import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-! # Native and placed Hadamards on the actual Seed output -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

/-- The placed preparation retains the entire reference and physical complement. -/
private def placedPreparationUnitary
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (environment : OracleModel.empty.Interpretation)
    (Reference : Register) : UnitaryOperator (ctx.register.prod Reference) :=
  UnitaryOperator.prodTensor ((preparation active ports).matrix environment)
    (1 : UnitaryOperator Reference)

private def PhysicalZeroSupported
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (Reference : Register)
    {C : Type} [Fintype C] (state : ExecutionState C (ctx.register.prod Reference)) : Prop :=
  ∀ record basis,
    (referenceBankCoordinates ports.wires ports.qubits Reference basis).1 ≠
      Partner.zeroBits active → (state.block record).matrix basis basis = 0

/-- Column agreement preserves the whole classical-quantum state on physical zero support. -/
private lemma NativePreparationOnZero.applyUnitary_eq
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    {ports : Ports ctx totalBits active} {environment : OracleModel.empty.Interpretation}
    {Reference : Register} {operator : UnitaryOperator (ctx.register.prod Reference)}
    (agrees : NativePreparationOnZero ports environment Reference operator)
    {C : Type} [Fintype C] (state : ExecutionState C (ctx.register.prod Reference))
    (support : PhysicalZeroSupported ports Reference state) :
    state.applyUnitary (fun _ => operator) =
      state.applyUnitary (fun _ => placedPreparationUnitary ports environment Reference) := by
  apply ExecutionState.ext
  intro record
  simp only [ExecutionState.applyUnitary_block]
  apply DensityOperator.ext
  refine DensityOperator.conjugation_eq_on_basis_support (state.block record)
    (fun basis => (referenceBankCoordinates ports.wires ports.qubits Reference basis).1 =
      Partner.zeroBits active) _ _ (support record) ?_
  intro column zero row
  exact agrees row column zero

/-- The placed preparation can replace the native digit Hadamard on the same true Seed state. -/
lemma common_chain_seed_native_preparation
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth totalBits : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel}
    (ports : Ports ctx totalBits (highRemaining + lowWidth + 1))
    (sameSelected : ports.wires = data.selectedSourceWires)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let seeded := Seed.windowSeedState data.physical environment Reference state
    PhysicalZeroSupported ports Reference seeded →
    seeded.applyUnitary (fun _ =>
      data.commonChainNativeDigitOperator (services := services) environment Reference) =
      seeded.applyUnitary
        (fun _ => placedPreparationUnitary ports environment.quantum Reference) := by
  intro seeded support
  exact NativePreparationOnZero.applyUnitary_eq
    (data.common_chain_native_preparation_on_zero ports sameSelected environment Reference)
    seeded support

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
