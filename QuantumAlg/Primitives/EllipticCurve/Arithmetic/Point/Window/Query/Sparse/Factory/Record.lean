module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.RuntimeDigit

/-! # Computational projections of the actual first-window input record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma first_record_selection {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address) :
    let math := firstConditionalMathData witness value branch control work address
    math.selection math.branch math.step =
      ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount (scalarWidth + 4))
        (branch.1.val, branch.2.val) (Window.Source.originalFirstIndex scalarWidth).row := rfl

lemma first_record_selected {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address) :
    let math := firstConditionalMathData witness value branch control work address
    math.selectedValue =
      (originalWindowSelectedData witness branch
        (Window.Source.originalFirstIndex scalarWidth)).toMathlib := rfl

lemma first_record_index_at {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream) :
    let math := firstConditionalMathData witness value branch control work address
    math.runtimeIndexAt physical
      ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity) =
        (firstPhysicalDigit physical witness value control work address).val := by
  dsimp only [FixedWindowColumnMathData.runtimeIndexAt]
  rw [first_conditional_math_initial]
  simp only [sameStream, selector_root, firstPhysicalDigit]

lemma first_record_enabled_at {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream) :
    let math := firstConditionalMathData witness value branch control work address
    math.enabledAt physical
      ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity) =
      Control.digitEnabled capacity (Window.Source.originalFirstIndex scalarWidth).stream
        ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
          (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
        ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)
        (rawOffsetAffineSeed physical witness value (control, (false, work)) address) := by
  dsimp only [FixedWindowColumnMathData.enabledAt]
  rw [first_conditional_math_initial, sameStream]

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
