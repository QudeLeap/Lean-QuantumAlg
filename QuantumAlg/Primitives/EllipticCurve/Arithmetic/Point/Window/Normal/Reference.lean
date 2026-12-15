/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Normal.Label
import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference

/-!
# Exact original-reference transport for the native normal toggle

The existing full-capacity native program acts beside an arbitrary reference
on the same ordered bank. Coherent sums retain every amplitude and original
reference label, with no cleanliness hypothesis on the original N or W.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Normal

noncomputable section

open Execution EncodedBit.WindowLookup
open scoped BigOperators

variable {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)

/-- The actual native ket law is phase exact on every complete binary label. -/
lemma window_normal_program_apply (environment : OracleModel.empty.Interpretation)
    (state : Raw capacity) :
    (Chain.Normal.program capacity).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          ((encoding capacity).encode state))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((encoding capacity).encode (Chain.Normal.step capacity state))) :=
  (Chain.Normal.program_realizes capacity environment).apply_encoded_ket state

/-- Placement preserves the complete original reference on both N sectors. -/
lemma window_normal_program_reference (environment : OracleModel.empty.Interpretation)
    (state : Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical _).toQuantum
          ctx.quantumLayout sameWires (Chain.Normal.program capacity)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) sameWires state reference) =
      encodedReferenceVector (QubitLayout.canonical _) sameWires
        (Chain.Normal.step capacity state) reference :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout sameWires
    (Chain.Normal.program capacity) environment state (Chain.Normal.step capacity state)
    (window_normal_program_apply environment state) reference

/-- Arbitrary original correlations and coherent amplitudes are retained by the same program. -/
lemma window_normal_program_reference_sum (environment : OracleModel.empty.Interpretation)
    {Index : Type} [Fintype Index] (states : Index → Raw capacity)
    {Reference : Register} (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical _).toQuantum
          ctx.quantumLayout sameWires (Chain.Normal.program capacity)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (∑ index, amplitude index • encodedReferenceVector (QubitLayout.canonical _)
        sameWires (states index) (reference index)) =
      ∑ index, amplitude index • encodedReferenceVector (QubitLayout.canonical _) sameWires
        (Chain.Normal.step capacity (states index)) (reference index) :=
  UnitaryCircuit.equalWires_reference_sum_of_eq ctx.quantumLayout sameWires
    (Chain.Normal.program capacity) environment states
    (fun index => Chain.Normal.step capacity (states index))
    (fun index => window_normal_program_apply environment (states index)) reference amplitude

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Normal
