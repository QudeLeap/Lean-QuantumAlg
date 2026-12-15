module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Seed

/-! # Pure first-window input facts for the unchanged current nominal domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse

lemma physical_basis_injective {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx) :
    Function.Injective (Seed.basis physical) := by
  intro left right equal
  apply (encoding capacity).encode_injective
  apply (QubitLayout.canonical (encoding capacity).width).basisEquiv.symm.injective
  exact (basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires).injective equal

def physicalRaw {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (basis : ctx.register.Index) : Raw capacity :=
  @Function.invFun (Raw capacity) ctx.register.Index
    ⟨Seed.blank 0 0 (false, (false, false)) (0, 0)⟩ (Seed.basis physical) basis

lemma physicalRaw_basis {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (state : Raw capacity) : physicalRaw physical (Seed.basis physical state) = state := by
  unfold physicalRaw
  exact @Function.leftInverse_invFun (Raw capacity) ctx.register.Index
    ⟨Seed.blank 0 0 (false, (false, false)) (0, 0)⟩ (Seed.basis physical)
      (physical_basis_injective physical) state

end Query.Sparse
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalRoutines.EllipticCurve
open ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse

variable {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)

def firstRowDigit (basis : ctx.register.Index) :=
  let index := Window.Source.originalFirstIndex scalarWidth
  let width := index.queryHighRemaining capacity + index.queryLowWidth capacity
  let bounded := index.queryAddressBound capacity
  let initial := physicalRaw physical basis
  RuntimeTable.index ((streamBit capacity index.stream).get initial)
    ((selector capacity index.stream width bounded).addressLabelAt width 0 (by omega) 0
      (by omega) initial)

end Query.Sparse
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalWorkspace
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

variable {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))

def firstPhysicalDigit (control work : Bool) (address : Address) :=
  RuntimeTable.index
    ((streamBit capacity (Window.Source.originalFirstIndex scalarWidth).stream).get
      (rawOffsetAffineSeed physical witness value (control, (false, work)) address))
    ((selector capacity (Window.Source.originalFirstIndex scalarWidth).stream
      ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
      ((Window.Source.originalFirstIndex scalarWidth).queryAddressBound capacity)).addressLabelAt
      ((Window.Source.originalFirstIndex scalarWidth).queryHighRemaining capacity +
        (Window.Source.originalFirstIndex scalarWidth).queryLowWidth capacity)
      0 (by omega) 0 (by omega)
      (rawOffsetAffineSeed physical witness value (control, (false, work)) address))

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

variable {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))

lemma first_physical_digit_basis (control work : Bool) (address : Address) :
    firstRowDigit (scalarWidth := scalarWidth) physical
      (Seed.basis physical
        (rawOffsetAffineSeed physical witness value (control, (false, work)) address)) =
      firstPhysicalDigit physical witness value control work address := by
  simp only [firstRowDigit, physicalRaw_basis, firstPhysicalDigit]

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
