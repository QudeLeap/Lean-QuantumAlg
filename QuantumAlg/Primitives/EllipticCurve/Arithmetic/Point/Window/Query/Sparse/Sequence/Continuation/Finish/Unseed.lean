/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Components.Encoded.Circuit.Reference

/-!
# The original paid reverse seed restores the complete blank workspace

The program is the existing oracle-free native dagger, acting on the
complete finite query output with its unchanged original control bits and
address. Its inverse action follows from the actual forward seed theorem.
No classical record or oracle history is assigned an inverse.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

/-- The actual original seed dagger restores all original blank auxiliary coordinates. -/
private lemma unseed_seeded_output
    (environment : OracleModel.empty.Interpretation) (data : Finish.WordInputs params capacity) :
    (unseedProgram physical).applyNormalized environment
        (Call.Phase.Window.ket
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
            data.input data.numerator data.flags data.address)) =
      Call.Phase.Window.ket
        (Seed.blank data.input data.numerator data.flags (data.address, 0)) := by
  have forward := Seed.program_blank physical environment data.input data.numerator data.flags
    (data.address, 0)
  let inverse := unseedProgram physical
  have inverse_eq :
      inverse.matrix environment = ((Seed.program physical).matrix environment)⁻¹ := by
    change ((Seed.program physical).dagger
      (AlgorithmGate.oracleFreeAdjoints .empty)).matrix environment = _
    rw [UnitaryCircuit.dagger_matrix]
    rw [Subsingleton.elim
      ((AlgorithmGate.oracleFreeAdjoints .empty).interpretation environment) environment]
    exact Unitary.star_eq_inv _
  exact (congrArg (inverse.applyNormalized environment) forward).symm.trans
    (UnitaryCircuit.Realizes.dagger_applyNormalized_applyNormalized
      (Seed.program physical) inverse inverse_eq _)

/-- The same actual placed reverse seed preserves the whole original external Reference. -/
lemma unseed_output_reference
    (environment : OracleModel.empty.Interpretation) (data : Finish.WordInputs params capacity)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
          ctx.quantumLayout physical.sameWires (unseedProgram physical)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) (Reference := Reference) reference) =
      Call.Sparse.Division.vector physical
        (Seed.blank data.input data.numerator data.flags (data.address, 0))
        (Reference := Reference) reference := by
  exact Call.Sparse.Division.native_reference (Reference := Reference) physical
    (unseedProgram physical) environment _ _ (unseed_seeded_output physical environment data)
    reference

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
