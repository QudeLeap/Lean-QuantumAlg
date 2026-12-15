module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Values

/-! # Original actual first-window input domain from real readout and branch facts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

private def NumericalBasisDomain {params : Arithmetic.Sparse.Parameters}
    {capacity tableRows count : Nat} {ctx : RuntimeCtx .quantum} {curve : CurveSpec capacity}
    {Branch : Type} (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (math : FixedWindowColumnMathData curve count Branch)
    (store : Store ctx) : Prop :=
  numericalInputDomain physical table math store (Seed.basis physical (math.initial physical))

private lemma numerical_basis_domain_of_fields {params : Arithmetic.Sparse.Parameters}
    {capacity tableRows count : Nat} {ctx : RuntimeCtx .quantum} {curve : CurveSpec capacity}
    {Branch : Type} (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (math : FixedWindowColumnMathData curve count Branch)
    (store : Store ctx) (values : TableFrame.TableValue curve table math.point store)
    (good : math.admissible = true) (prefixPointEq : math.firstGroup = math.prefixPoint)
    (addend : math.selection math.branch math.step = true → math.selectedGroup = math.stepPoint)
    (represented : math.selection math.branch math.step = true →
      math.selectedValue = math.currentPoint physical)
    (enabled : math.enabled physical = math.selection math.branch math.step) :
    NumericalBasisDomain physical table math store :=
  ⟨rfl, values, good, prefixPointEq, addend, represented, enabled⟩

lemma first_conditional_domain_from_good_match_any {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : physical.width =
      Nat.add ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
        ((Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity))
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ Nat.le witness.instanceData.subgroupOrder (SmallOrder.cutoff scalarWidth))
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value) (store : Store ctx)
    (values : TableFrame.TableValue witness.curve table
      (signedRowPoint witness ((Window.Source.originalFirstIndex scalarWidth).stream.val != 0)
        (originalWindowTableIndex (Window.Source.originalFirstIndex scalarWidth))) store)
    (branch : originalCompleteBranch scalarWidth)
    (good : originalFirstGoodEvent witness value branch = true)
    (control work : Bool) (address : Address)
    (matched : firstPhysicalDigit physical witness value control work address =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    numericalInputDomain physical table
      (firstConditionalMathData witness value branch control work address) store
      (Seed.basis physical
        ((firstConditionalMathData witness value branch control work address).initial
          physical)) := by
  let math := firstConditionalMathData witness value branch control work address
  let index := Window.Source.originalFirstIndex scalarWidth
  have offsetFacts := original_first_offset_group_facts witness value domain branch good
  have logicalValues := original_window_logical_table_value witness index table store values
  exact numerical_basis_domain_of_fields physical table math store logicalValues
    ((math.admissible_iff).mpr offsetFacts.1) offsetFacts.2
    (originalWindowSelectedData_group witness large branch index)
    (first_conditional_represented_any physical sameStream sameWidth witness large value branch
      control work address matched)
    (first_conditional_enabled_any physical sameStream sameWidth witness value branch
      control work address matched)

private lemma first_conditional_domain_from_seed_basis {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : physical.width =
      Nat.add ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
        ((Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity))
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ Nat.le witness.instanceData.subgroupOrder (SmallOrder.cutoff scalarWidth))
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value) (store : Store ctx)
    (values : TableFrame.TableValue witness.curve table
      (signedRowPoint witness ((Window.Source.originalFirstIndex scalarWidth).stream.val != 0)
        (originalWindowTableIndex (Window.Source.originalFirstIndex scalarWidth))) store)
    (branch : originalCompleteBranch scalarWidth)
    (good : originalFirstGoodEvent witness value branch = true)
    (control work : Bool) (address : Address) (basis : ctx.register.Index)
    (sameBasis : basis = Seed.basis physical
      (rawOffsetAffineSeed physical witness value (control, (false, work)) address))
    (matchedBasis : firstRowDigit (scalarWidth := scalarWidth) physical basis =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    numericalInputDomain physical table
      (firstConditionalRowMathData physical witness value branch basis) store basis := by
  subst basis
  have matched :=
    (first_physical_digit_basis physical witness value control work address).symm.trans matchedBasis
  have actual := first_conditional_domain_from_good_match_any physical table sameStream sameWidth
    witness large value domain store values branch good control work address matched
  exact first_conditional_basis_domain_transport physical table witness value branch
    control work address store actual

lemma first_conditional_domain_from_seedH_entry_any {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (sameStream : physical.stream = (Window.Source.originalFirstIndex scalarWidth).stream)
    (sameWidth : physical.width =
      Nat.add ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
        ((Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity))
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ Nat.le witness.instanceData.subgroupOrder (SmallOrder.cutoff scalarWidth))
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value) (store : Store ctx)
    (values : TableFrame.TableValue witness.curve table
      (signedRowPoint witness ((Window.Source.originalFirstIndex scalarWidth).stream.val != 0)
        (originalWindowTableIndex (Window.Source.originalFirstIndex scalarWidth))) store)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (reference : Reference.Index) (row : (ctx.register.prod Reference).Index)
    (entry : Sequence.seedHReferenceEntry physical
      (Window.Source.originalFirstIndex scalarWidth).stream
      (Nat.add ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity)
        ((Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity))
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)
      environment Reference
      (originalOffsetBlank value) reference row ≠ 0)
    (branch : originalCompleteBranch scalarWidth)
    (good : originalFirstGoodEvent witness value branch = true)
    (matchedRow : firstRowDigit (scalarWidth := scalarWidth) physical row.1 =
      originalWindowQueryDigit branch (Window.Source.originalFirstIndex scalarWidth) capacity) :
    numericalInputDomain physical table
      (firstConditionalRowMathData physical witness value branch row.1) store row.1 := by
  obtain ⟨control, work, address, label⟩ := rawOffsetAffineSeed_h_label witness value domain
    physical (Window.Source.originalFirstIndex scalarWidth).stream
    ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
      (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
    ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)
    environment Reference reference row entry
  exact first_conditional_domain_from_seed_basis physical table sameStream sameWidth
    witness large value domain store values branch good control work address row.1
    (congrArg Prod.fst label) matchedRow

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
