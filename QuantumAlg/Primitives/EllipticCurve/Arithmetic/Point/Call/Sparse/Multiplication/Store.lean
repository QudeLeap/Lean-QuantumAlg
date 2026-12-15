/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Clear
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Semantics

/-!
# Actual chronological Store interfaces of the same complete multiplication operators

The classical service state and History remain in the original records.
The quantum operators use precisely the Store projections of those same
records. These equalities only separate their genuine mathematical roles;
no record, outcome, classical update or interpretation is replaced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

/-- The actual ordered writes and paid mask packing follow the real prefix Store. -/
def resetStore {services : ClassicalOracleModel} (store : Store ctx)
    (path : ResetOutcome (services := services) physical.frame) : Store ctx :=
  measuredWordFinalStore (oracles := .empty) (services := services) (QubitLayout.canonical _)
    physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator)
    physical.results.output physical.results.mask
    (physical.beforeRecord (services := services) .multiplication store).1 path

/-- Full records and the actual Store-only update have the identical Store projection. -/
lemma sparse_multiplication_branch_reset_store
    {services : ClassicalOracleModel} {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    (Record.stageResetLabel physical.frame (Blocks.head physical .multiplication)
      (Record.stageBeforeLabel (Blocks.head physical .multiplication)
        (physical.beforeRecord (services := services) .multiplication) original) path).1 =
      resetStore (services := services) physical original.1 path := rfl

/-- The same complete Kraus product, using only its actual chronological Store projections. -/
def branchAtStore {services : ClassicalOracleModel}
    (environment : (Control.model services).Environment) (Reference : Register)
    (store : Store ctx) (path : ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
      (physical.tailOperator (services := services) .multiplication environment
        (resetStore (services := services) physical store path))
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
    resetKraus (services := services) physical.frame
      (physical.beforeRecord (services := services) .multiplication store).1 path
      environment.quantum Reference *
    (UnitaryOperator.prodTensor
      (physical.beforeOperator (services := services) .multiplication environment store)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

/-- Every original hidden state and chronological History has this exact same operator. -/
lemma sparse_multiplication_branch_at_store
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    branch (services := services) physical environment Reference original path =
      branchAtStore (services := services) physical environment Reference original.1 path := rfl

/-- The real normal native child retains Store before this exact multiplication operator. -/
def normalCallAtStore {services : ClassicalOracleModel}
    (environment : (Control.model services).Environment) (Reference : Register)
    (store : Store ctx) (path : ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  branchAtStore (services := services) physical environment Reference store path *
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (services := services) (Chain.Normal.program capacity)
        environment store)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

/-- The full record-based normal/Call family retains every History and this same actual operator. -/
lemma sparse_multiplication_normal_at_store
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    normalCallOperator (services := services) physical environment Reference original path =
      normalCallAtStore (services := services) physical environment Reference original.1 path := rfl

/-- The actual final native E clear follows this same complete measured Call. -/
def normalClearCallAtStore {services : ClassicalOracleModel}
    (environment : (Control.model services).Environment) (Reference : Register)
    (store : Store ctx) (path : ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
      (physical.nativeOperator (services := services)
        (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
        environment store) (1 : UnitaryOperator Reference) :
          HilbertOperator (ctx.register.prod Reference)) *
    normalCallAtStore (services := services) physical environment Reference store path

/-- Every actual record retains its hidden state/History and exactly this complete operator. -/
lemma sparse_multiplication_normal_clear_at_store
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    normalClearCallOperator (services := services) physical environment Reference original path =
      normalClearCallAtStore (services := services) physical environment Reference
        original.1 path := rfl

/-- The actual recorded normal/Call/clear family acts through the same chronological Store.
Hidden state and History remain arbitrary components of every original complete record. -/
lemma sparse_multiplication_normal_clear_store_reference
    (prime : (Arithmetic.Sparse.modulus params).Prime)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Window.Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment)
    (store : Store ctx) (recordTail : services.HiddenState × History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    let initial := (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input numerator (control, (false, work)), (address, 0))
    let selected := Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound initial && !decide (input = 0)
    let final := (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input
      (if selected then product params physical.within input numerator else numerator)
      (control, (selected, work)), (address, 0))
    HilbertOperator.applyVec
      (normalClearCallAtStore (services := services) physical environment Reference store
        (multiplicationOutcomePath (services := services) physical seed outcome))
      (Division.vector physical
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound initial)
        reference) = NormalizedVector.invSqrt2 ^ capacity •
          Division.vector physical final reference := by
  intro initial selected final
  have actual := sparse_multiplication_normal_clear_call_reference
    (services := services) (History := History) (Reference := Reference) physical
    prime input numerator control work address inputBound numeratorBound environment
    (@Prod.mk (Store ctx) (services.HiddenState × History) store recordTail) seed outcome reference
  have same := sparse_multiplication_normal_clear_at_store
    (services := services) (History := History) physical environment Reference
    (@Prod.mk (Store ctx) (services.HiddenState × History) store recordTail)
    (multiplicationOutcomePath (services := services) physical seed outcome)
  have applied := congrArg (fun operator : HilbertOperator (ctx.register.prod Reference) =>
    HilbertOperator.applyVec operator
      (Division.vector physical
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound initial)
        reference)) same
  exact applied.symm.trans actual

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
