module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Selection
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Row
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Domain

/-! # Pure first-window input facts for the unchanged current nominal domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma original_offset_affine_group {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth) (scalar : Nat)
    (first : AffinePoint witness.curve.curve)
    (represented : first.toMathlib = scalar • witness.instanceData.basePoint.toMathlib) :
    first.toGroupPoint = witness.instanceData.basePoint.toGroupPoint ^ scalar := by
  apply (groupPointEquiv witness.curve.curve).injective
  change first.toMathlib = (witness.instanceData.basePoint.toGroupPoint ^ scalar).toMathlib
  rw [groupPoint_pow_toMathlib]
  exact represented

lemma original_first_prefix_value {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth) (scalar : Nat)
    (first : AffinePoint witness.curve.curve)
    (represented : first.toMathlib = scalar • witness.instanceData.basePoint.toMathlib)
    {Branch : Type} (count : Nat) (selection : Branch → Fin count → Bool)
    (addend : Fin count → witness.curve.curve.GroupPoint) (branch : Branch)
    (step : Fin count) (zero : step.val = 0) :
    first.toGroupPoint = witness.instanceData.basePoint.toGroupPoint ^ scalar *
      ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch step.val := by
  rw [zero]
  simpa only [ExceptionalOffsetAveraging.prefixMultiplier, List.take_zero, List.foldl_nil,
    mul_one] using original_offset_affine_group witness scalar first represented

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

private lemma prefixMultiplier_zero {G Branch : Type} [Group G]
    (count : Nat) (select : Branch → Fin count → Bool) (addend : Fin count → G)
    (branch : Branch) :
    ExceptionalOffsetAveraging.prefixMultiplier count select addend branch 0 = (1 : G) := by
  simp only [ExceptionalOffsetAveraging.prefixMultiplier, List.take_zero, List.foldl_nil]

private lemma original_first_step_zero (scalarWidth : Nat) :
    @Fin.val _ (Window.Source.originalFirstStep scalarWidth) = 0 := rfl

private lemma original_first_offset_admissible {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value)
    (branch : originalCompleteBranch scalarWidth)
    (event : originalFirstGoodEvent witness value branch = true) :
    let first := (rawOffsetAffineData witness value).2
    ExceptionalOffsetAveraging.Admissible
      (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
      (originalWindowSelected (scalarWidth + 4))
      (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
      first.toGroupPoint branch := by
  let first := (rawOffsetAffineData witness value).2
  have scalar := rawOffsetAffineData_spec witness value domain
  have group := original_offset_affine_group witness (rawOffsetAffineData witness value).1 first
    scalar.2.2.1
  have good := (originalFirstGoodEvent_iff witness value branch).mp event
  rw [← group] at good
  exact good

section

attribute [local implicit_reducible] originalCompleteBranch

lemma original_first_offset_group_facts {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value)
    (branch : originalCompleteBranch scalarWidth)
    (event : originalFirstGoodEvent witness value branch = true) :
    let first := (rawOffsetAffineData witness value).2
    ExceptionalOffsetAveraging.Admissible
      (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
      (originalWindowSelected (scalarWidth + 4))
      (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
      first.toGroupPoint branch ∧
    first.toGroupPoint = first.toGroupPoint *
      ExceptionalOffsetAveraging.prefixMultiplier
        (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
        (originalWindowSelected (scalarWidth + 4))
        (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
        branch (Window.Source.originalFirstStep scalarWidth).val := by
  constructor
  · exact original_first_offset_admissible witness value domain branch event
  · rw [original_first_step_zero, prefixMultiplier_zero, mul_one]

end

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

def firstConditionalMathData {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address) :
    FixedWindowColumnMathData witness.curve
      (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
      (originalCompleteBranch scalarWidth) :=
  @FixedWindowColumnMathData.mk capacity witness.curve
    (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
    (originalCompleteBranch scalarWidth)
    (originalWindowPoint witness (Window.Source.originalFirstIndex scalarWidth))
    (rawOffsetAffineData witness value).2
    (originalWindowSelectedData witness branch (Window.Source.originalFirstIndex scalarWidth))
    (originalWindowSelected (scalarWidth + 4)) (originalWindowAddend witness branch)
    (rawOffsetAffineData witness value).2.toGroupPoint branch
    (Window.Source.originalFirstStep scalarWidth) control work address

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma first_conditional_math_initial {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address) :
    (firstConditionalMathData witness value branch control work address).initial physical =
      rawOffsetAffineSeed physical witness value (control, (false, work)) address := rfl

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

def firstConditionalRowMathData {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (basis : ctx.register.Index) :
    FixedWindowColumnMathData witness.curve
      (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
      (originalCompleteBranch scalarWidth) :=
  let actual := physicalRaw physical basis
  firstConditionalMathData witness value branch actual.1.2.1 actual.1.2.2.2 actual.2.1

lemma first_conditional_row_math_basis {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address) :
    firstConditionalRowMathData physical witness value branch
        (Seed.basis physical
          (rawOffsetAffineSeed physical witness value (control, (false, work)) address)) =
      firstConditionalMathData witness value branch control work address := by
  simp only [firstConditionalRowMathData, physicalRaw_basis, rawOffsetAffineSeed,
    affineSeed_flags]
  rfl

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

lemma first_conditional_basis_domain_transport {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (store : Store ctx)
    (given : numericalInputDomain physical table
      (firstConditionalMathData witness value branch control work address) store
      (Seed.basis physical
        ((firstConditionalMathData witness value branch control work address).initial physical))) :
    numericalInputDomain physical table
      (firstConditionalRowMathData physical witness value branch
        (Seed.basis physical
          (rawOffsetAffineSeed physical witness value (control, (false, work)) address))) store
      (Seed.basis physical
        (rawOffsetAffineSeed physical witness value (control, (false, work)) address)) := by
  rw [first_conditional_row_math_basis]
  rw [first_conditional_math_initial] at given
  exact given

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
