/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program

/-! # Actual sparse numerical enable -/

/-! # The actual whole-digit Enable program on the original full label and Reference. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_enable_reference {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) (state : Raw capacity)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
          ctx.quantumLayout same (Enable.program capacity stream width bounded)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _) same
        state (Reference := Reference) reference) =
      encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _) same
        (Enable.step capacity stream width bounded state) (Reference := Reference) reference :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout same
    (Enable.program capacity stream width bounded) environment state _
    ((Enable.program_realizes capacity stream width bounded environment).apply_encoded_ket state)
    reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The actual stored native Enable operator retains its precise complete-label action. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_enable_native_reference {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (state : Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.nativeOperator
          (Enable.program capacity physical.stream physical.width physical.widthBound)
          environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _)
        physical.sameWires state (Reference := Reference) reference) =
      encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _)
        physical.sameWires
        (Enable.step capacity physical.stream physical.width physical.widthBound state)
        (Reference := Reference) reference :=
  original_enable_reference physical.sameWires physical.stream physical.width
    physical.widthBound environment.quantum state reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The actual stored native Enable operator retains its precise complete-label action. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_clear_enable_native_reference {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (state : Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.nativeOperator
          (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
          environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _)
        physical.sameWires state (Reference := Reference) reference) =
      encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _)
        physical.sameWires
        (Enable.step capacity physical.stream physical.width physical.widthBound state)
        (Reference := Reference) reference :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
    environment.quantum state _
    ((Enable.inverseProgram_realizes capacity physical.stream physical.width physical.widthBound
      environment.quantum).apply_encoded_ket state) reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
