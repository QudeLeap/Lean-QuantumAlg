/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Storage

/-!
# The actual third query on the complete returned numerical division label

The real operator reads its supplied Store and its complete canonical X/Y label.
The complete division supplies this Store by table retention and supplies the
same seeded interface by its separate complete-label equality. No seed executes.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

/-- The actual initial raw label of query three, including its original zero tail. -/
private def thirdQuerySeed (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) : Raw capacity :=
  Seed.seeded data.physical input numerator flags (address, 0)

/-- The independent complete cleared label computed by the third query's arithmetic stages. -/
def thirdQueryLabel (store : Store ctx) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) : Raw capacity :=
  (queryStages params data.physical.within data.source.stream data.source.highRemaining
    data.source.lowWidth data.source.bounded data.source.fits
    (RuntimeTable.storedWordTable (data.source.parameters 2) store) 2
    (Seed.seeded data.physical input numerator flags (address, 0))).2.2

/-- The named cleared label is exactly the raw target of the seeded query law. -/
private lemma thirdQueryLabel_matchesStages (store : Store ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    @Eq (Raw capacity)
      (queryStages params data.physical.within data.source.stream data.source.highRemaining
        data.source.lowWidth data.source.bounded data.source.fits
        (RuntimeTable.storedWordTable (data.source.parameters 2) store) 2
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.physical.inversionWithin
          input numerator flags address)).2.2
      (data.thirdQueryLabel store input numerator flags address) := rfl

/-- The original paid scale multiplies the complete returned third-query label. -/
private def thirdQueryFinalVector (store : Store ctx) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (Reference : Register) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  let vector : HilbertVector (ctx.register.prod Reference) :=
    @windowReferenceVector params capacity ctx data.physical
      (data.thirdQueryLabel store input numerator flags address) Reference reference
  @RuntimeTable.paidScaledVector (ctx.register.prod Reference) capacity vector

/-- The complete actual input vector to the third query, with the unchanged reference. -/
private def thirdQueryInitialVector (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (Reference : Register) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  @windowReferenceVector params capacity ctx data.physical
    (data.thirdQuerySeed input numerator flags address) Reference reference

private def thirdColumnEquality {R : Register} (operator : HilbertOperator R)
    (initial final : HilbertVector R) : Prop :=
  @Eq (HilbertVector R) (@HilbertOperator.applyVec R operator initial) final

section

attribute [local irreducible] Arithmetic.Sparse.modulus

variable {services : ClassicalOracleModel}
  (store : Store ctx)
  (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (values : TableFrame.TableValue curve data.table point store)
  (environment : (Call.Control.model services).Environment)
  (Reference : Register) (reference : Reference.Index)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
  (inputBound : input.val < Arithmetic.Sparse.modulus params)
  (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)

include sameModulus values in
/-- The actual returned table supplies the third occurrence's complete storage laws. -/
private lemma thirdQueryCycleStorage :
    RuntimeTable.CycleStorage (data.source.parameters 2) store
      (Arithmetic.Sparse.modulus params) :=
  @allocated_query_storage params capacity ctx data.physical.sameWires data.physical.stream
    highRemaining lowWidth bounded data.fits data.table data.feedback curve sameModulus point
    store values 2

variable (storage : RuntimeTable.CycleStorage (data.source.parameters 2) store
  (Arithmetic.Sparse.modulus params))
  (third : @Inputs.Outcome capacity ctx data.source services 2)

/-- The full retained third-query column, at the actual store and named outcome. -/
private def ThirdQueryColumnAt : Prop :=
  let joint : Register := ctx.register.prod Reference
  let final : HilbertVector joint :=
    @thirdQueryFinalVector params capacity highRemaining lowWidth ctx bounded data
      store input numerator flags address Reference reference
  let initial : HilbertVector joint :=
    @thirdQueryInitialVector params capacity highRemaining lowWidth ctx bounded data
      input numerator flags address Reference reference
  let operator : HilbertOperator joint :=
    @Inputs.operator capacity ctx data.source params data.physical.within services
      2 environment Reference store third
  @thirdColumnEquality joint operator initial final

include inputBound numeratorBound storage in
/-- The exact third column follows from the seeded query law at this store and outcome. -/
private lemma thirdQueryColumnFromStorage :
    data.ThirdQueryColumnAt store environment Reference reference input numerator flags address
      third := by
  have ordinary : (2 : Fin 6).val ≠ 3 := by decide
  let predicted : Raw capacity := data.thirdQueryLabel store input numerator flags address
  have target := @thirdQueryLabel_matchesStages params capacity highRemaining lowWidth ctx bounded
    data store input numerator flags address
  have column := @input_seeded_target_column params capacity ctx services data.physical.within
    data.source 2 ordinary store environment Reference reference third
    data.physical.inversionWithin input numerator flags address inputBound numeratorBound storage
    predicted target
  exact column

include sameModulus values inputBound numeratorBound in
/-- The actual third quantum query consumes a complete returned label on the supplied Store. -/
lemma thirdQuery_on_store_column :
    ∀ outcome : @Inputs.Outcome capacity ctx data.source services 2,
      data.ThirdQueryColumnAt store environment Reference reference input numerator flags address
        outcome := by
  intro third
  exact data.thirdQueryColumnFromStorage store environment Reference reference input numerator flags
    address inputBound numeratorBound (data.thirdQueryCycleStorage store curve sameModulus point
      values) third

end

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
