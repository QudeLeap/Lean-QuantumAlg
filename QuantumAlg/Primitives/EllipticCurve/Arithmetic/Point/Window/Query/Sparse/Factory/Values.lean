module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Record

/-! # Actual first-window selected and enabled value consumers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

lemma original_window_logical_table_value {capacity scalarWidth length : Nat}
    {ctx : RuntimeCtx .quantum} (witness : Input.Witness capacity scalarWidth)
    (index : Sampling.WindowIndex (scalarWidth + 4)) (table : TableFrame ctx capacity length)
    (store : Store ctx)
    (values : TableFrame.TableValue witness.curve table
      (signedRowPoint witness (index.stream.val != 0) (originalWindowTableIndex index)) store) :
    TableFrame.TableValue witness.curve table (originalWindowPoint witness index) store := by
  rw [← original_window_factory_point witness index]
  exact values

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma first_conditional_represented_any {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : physical.width =
      (Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (matched : firstPhysicalDigit physical witness value control work address =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    let math := firstConditionalMathData witness value branch control work address
    math.selection math.branch math.step = true →
      math.selectedValue = math.currentPoint physical := by
  intro math active
  have actual := original_window_branch_represented_of_digit witness large branch
    (Window.Source.originalFirstIndex scalarWidth)
    (firstPhysicalDigit physical witness value control work address) matched
    ((first_record_selection witness value branch control work address).symm.trans active)
  exact (first_record_selected witness value branch control work address).trans
    (actual.trans
      ((congrArg (fun digit : Nat => digit •
          originalWindowPoint witness (Window.Source.originalFirstIndex scalarWidth))
        (first_record_index_at physical witness value branch control work address
          sameStream)).symm.trans
        (math.currentPoint_eq_at physical _
          ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)
          sameWidth).symm))

lemma first_conditional_represented {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : WindowProgramData params capacity
      ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
      ((Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity) ctx
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity))
    (sameStream : data.physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : data.physical.width =
      (Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (matched : firstPhysicalDigit data.physical witness value control work address =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    let math := firstConditionalMathData witness value branch control work address
    math.selection math.branch math.step = true →
      math.selectedValue = math.currentPoint data.physical := by
  exact first_conditional_represented_any
    data.physical sameStream sameWidth witness large value branch control work address matched

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma first_conditional_enabled_any {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : physical.width =
      (Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (matched : firstPhysicalDigit physical witness value control work address =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    let math := firstConditionalMathData witness value branch control work address
    math.enabled physical = math.selection math.branch math.step := by
  intro math
  exact (math.enabled_eq_at physical _
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity) sameWidth).trans
    ((first_record_enabled_at physical witness value branch control work address
      sameStream).trans
      ((runtime_digit_enabled_eq_index capacity
        (Window.Source.originalFirstIndex scalarWidth).stream _
        ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)
        (rawOffsetAffineSeed physical witness value (control, (false, work)) address)).trans
        ((original_window_branch_enabled_of_digit branch
          (Window.Source.originalFirstIndex scalarWidth)
          (firstPhysicalDigit physical witness value control work address) matched).trans
          (first_record_selection witness value branch control work address).symm)))

lemma first_conditional_enabled {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : WindowProgramData params capacity
      ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
      ((Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity) ctx
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity))
    (sameStream : data.physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : data.physical.width =
      (Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (control work : Bool) (address : Address)
    (matched : firstPhysicalDigit data.physical witness value control work address =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    let math := firstConditionalMathData witness value branch control work address
    math.enabled data.physical = math.selection math.branch math.step := by
  exact first_conditional_enabled_any
    data.physical sameStream sameWidth witness value branch control work address matched

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
