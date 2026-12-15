/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Selector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Hadamard.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Word.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit

/-! # Native sparse-window Hadamard on the physical zero-bank columns -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

namespace Query.Sparse.Source.WindowProgramData

/-- Agreement of the actual and placed Hadamards on the selected physical bank's
zero columns, with the complete spectator and external reference indices. -/
def NativePreparationOnZero {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (environment : OracleModel.empty.Interpretation)
    (Reference : Register) (operator : UnitaryOperator (ctx.register.prod Reference)) : Prop :=
  ∀ row column : (ctx.register.prod Reference).Index,
    (referenceBankCoordinates ports.wires ports.qubits Reference column).1 =
        Partner.zeroBits active →
      operator.1 row column = preparationOperator ports environment Reference row column

private lemma digitH_preparation_on_zero
    {capacity width totalBits : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires) (stream : Fin 2) (bounded : width ≤ 15)
    (ports : Ports ctx totalBits (width + 1))
    (sameSelected : ports.wires = placedWordWires
      (QubitLayout.canonical (encoding capacity).width) same
      (Enable.layout capacity stream width bounded).source
      (Enable.layout capacity stream width bounded).source_injective)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    NativePreparationOnZero ports environment Reference (UnitaryOperator.prodTensor
      ((Sequence.digitH same stream width bounded).matrix environment)
      (1 : UnitaryOperator Reference)) := by
  intro row column zero
  exact window_word_preparation_runtime_zero_column _ same _ _ ports sameSelected
    environment Reference row column zero

/-- Each actual digit-H column whose selected physical word is zero agrees with the
placed preparation, with the whole spectator and external reference index intact. -/
lemma common_chain_native_preparation_on_zero
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth totalBits : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel}
    (ports : Ports ctx totalBits (highRemaining + lowWidth + 1))
    (sameSelected : ports.wires = data.selectedSourceWires)
    (environment : (Call.Control.model services).Environment) (Reference : Register) :
    NativePreparationOnZero ports environment.quantum Reference
      (data.commonChainNativeDigitOperator (services := services) environment Reference) := by
  exact digitH_preparation_on_zero (capacity := capacity)
    data.source.sameWires data.source.stream bounded ports sameSelected
    environment.quantum Reference

end Query.Sparse.Source.WindowProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
