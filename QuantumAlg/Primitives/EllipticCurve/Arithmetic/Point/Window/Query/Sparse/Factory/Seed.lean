module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Input
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Hadamard

/-! # Complete offset, flags, address and Reference of the actual one-Seed/H source row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Sequence

def seedHReferenceEntry {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (initial : Raw capacity) (reference : Reference.Index)
    (row : (ctx.register.prod Reference).Index) : ℂ :=
  ((UnitaryOperator.prodTensor
    ((digitH physical.sameWires stream width bounded).matrix environment)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
    (UnitaryOperator.prodTensor ((Query.Sparse.Seed.native physical).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)))
    row (Query.Sparse.Seed.basis physical initial, reference)

end Query.Sparse.Sequence
namespace Query.Sparse.Source

def rawOffsetAffineSeed {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (flags : Frame.Controls) (address : Address) : Raw capacity :=
  affineSeed physical witness.curve (Window.Source.rawOffsetAffineData witness value).2
    flags address

private lemma rawOffsetBlank_as_seedBlank {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : Window.Source.rawOffsetDomain witness value) :
    let actual := (Window.Source.rawOffsetAffineData witness value).2
    Window.Source.originalOffsetBlank value =
      Seed.blank (coordinateWord witness.curve actual.x) (coordinateWord witness.curve actual.y)
        (false, (false, false)) (0, 0) :=
  (Window.Source.rawOffsetAffineData_spec witness value domain).2.2.2

private lemma seedHReferenceEntry_blank_label {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) {Reference : Register} (reference : Reference.Index)
    (row : (ctx.register.prod Reference).Index)
    (nonzero : Sequence.seedHReferenceEntry physical stream width bounded environment
      Reference (Seed.blank input numerator flags tail) reference row ≠ 0) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      row = (Seed.basis physical (Seed.seeded physical input numerator nextFlags
        (nextAddress, tail.2)), reference) ∧ nextFlags.2.1 = flags.2.1 :=
  seed_digitH_reference_label physical stream width bounded environment
    input numerator flags tail reference row nonzero

private lemma nonzero_of_seedEntry_eq {State : Type} (entry : State → ℂ)
    {original blank : State} (same : original = blank) (nonzero : entry original ≠ 0) :
    entry blank ≠ 0 := fun zero => nonzero ((congrArg entry same).trans zero)

private lemma seedLabels_normal_zero {Value : Type} (label : Frame.Controls → Address → Value)
    (row : Value)
    (existsLabel : ∃ flags : Frame.Controls, ∃ address : Address,
      row = label flags address ∧ flags.2.1 = false) :
    ∃ control work : Bool, ∃ address : Address,
      row = label (control, (false, work)) address := by
  obtain ⟨⟨control, normal, work⟩, address, actual, normalZero⟩ := existsLabel
  exact ⟨control, work, address,
    actual.trans (congrArg (fun mode => label (control, (mode, work)) address) normalZero)⟩

private lemma seedState_eq_affineSeed {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (affine : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address) :
    Seed.seeded physical (coordinateWord curve affine.x) (coordinateWord curve affine.y)
        flags (address, 0) =
      @affineSeed params capacity ctx physical curve affine flags address := rfl

private def blankSeedControls : Frame.Controls := (false, (false, false))

private def blankSeedSuffix (capacity : Nat) : Address × Extra capacity := (0, 0)

private def seedHRawLabel {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) {Reference : Register} (reference : Reference.Index)
    (flags : Frame.Controls) (address : Address) : (ctx.register.prod Reference).Index :=
  (Seed.basis physical
    (@Seed.seeded params capacity ctx physical input numerator flags (address, 0)), reference)

private lemma seedHRawLabel_of_blank {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (origin : Raw capacity)
    (same : origin = Seed.blank input numerator blankSeedControls (blankSeedSuffix capacity))
    {Reference : Register} (reference : Reference.Index) (row : (ctx.register.prod Reference).Index)
    (nonzero : Sequence.seedHReferenceEntry physical stream width bounded environment
      Reference origin reference row ≠ 0) :
    ∃ control work : Bool, ∃ address : Address,
      row = seedHRawLabel physical input numerator reference (control, (false, work)) address := by
  let entry (initial : Raw capacity) : ℂ :=
    Sequence.seedHReferenceEntry physical stream width bounded environment Reference
      initial reference row
  have supported := nonzero_of_seedEntry_eq entry same nonzero
  have found := @seedHReferenceEntry_blank_label params capacity ctx physical stream width bounded
    environment input numerator blankSeedControls (blankSeedSuffix capacity)
    Reference reference row supported
  exact seedLabels_normal_zero (seedHRawLabel physical input numerator reference) row found

private lemma seedHRawLabel_eq_affineSeed {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (affine : AffinePoint curve.curve)
    {Reference : Register} (reference : Reference.Index)
    (flags : Frame.Controls) (address : Address) :
    seedHRawLabel physical (@coordinateWord capacity curve affine.x)
        (@coordinateWord capacity curve affine.y) reference flags address =
      (Seed.basis physical (@affineSeed params capacity ctx physical curve affine flags address),
        reference) :=
  congrArg (fun raw : Raw capacity => (Seed.basis physical raw, reference))
    (seedState_eq_affineSeed physical curve affine flags address)

private lemma seedLabels_transport {Value : Type} (source target : Frame.Controls → Address → Value)
    (row : Value) (agreement : ∀ flags address, source flags address = target flags address)
    (found : ∃ control work : Bool, ∃ address : Address,
      row = source (control, (false, work)) address) :
    ∃ control work : Bool, ∃ address : Address,
      row = target (control, (false, work)) address := by
  obtain ⟨control, work, address, read⟩ := found
  exact ⟨control, work, address, read.trans (agreement (control, (false, work)) address)⟩

private lemma seedHLabel_of_affineBlank {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (curve : CurveSpec capacity) (affine : AffinePoint curve.curve) (origin : Raw capacity)
    (same : origin = Seed.blank (coordinateWord curve affine.x) (coordinateWord curve affine.y)
      (false, (false, false)) (0, 0))
    {Reference : Register} (reference : Reference.Index) (row : (ctx.register.prod Reference).Index)
    (nonzero : Sequence.seedHReferenceEntry physical stream width bounded environment
      Reference origin reference row ≠ 0) :
    ∃ control work : Bool, ∃ address : Address,
      row = (Seed.basis physical
        (@affineSeed params capacity ctx physical curve affine (control, (false, work)) address),
          reference) := by
  have found := @seedHRawLabel_of_blank params capacity ctx physical stream width bounded
    environment (@coordinateWord capacity curve affine.x) (@coordinateWord capacity curve affine.y)
    origin same Reference reference row nonzero
  exact seedLabels_transport _ _ row
    (@seedHRawLabel_eq_affineSeed params capacity ctx physical curve affine
      Reference reference) found

lemma rawOffsetAffineSeed_h_label {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : Window.Source.rawOffsetDomain witness value)
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (reference : Reference.Index) (row : (ctx.register.prod Reference).Index)
    (nonzero : Sequence.seedHReferenceEntry physical stream width bounded environment
      Reference (Window.Source.originalOffsetBlank value) reference row ≠ 0) :
    ∃ control work : Bool, ∃ address : Address,
      row = (Seed.basis physical (rawOffsetAffineSeed physical witness value
        (control, (false, work)) address), reference) := by
  exact @seedHLabel_of_affineBlank params capacity ctx physical stream width bounded environment
    witness.curve (Window.Source.rawOffsetAffineData witness value).2
    (Window.Source.originalOffsetBlank value) (rawOffsetBlank_as_seedBlank witness value domain)
    Reference reference row nonzero

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
