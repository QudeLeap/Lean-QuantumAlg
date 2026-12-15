/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.PhaseColumn
import QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Inverse

/-! # The certified actual inverse has the selected phase and complete bounded readout Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {ctx : RuntimeCtx .quantum} {total active : Nat}
  (ports : Ports ctx total active) (services : ClassicalOracleModel)
  (environment : (Call.Control.model services).Environment) (Reference : Register)
  {History : Type} [Fintype History]
  (state : State ctx Reference (services.HiddenState × History))
  (entry : Store ctx × (services.HiddenState × History)) (outcome : Bits active)

private lemma actual_inverse_record_store :
    ((certified_window_inverse ports services environment Reference state).record
        entry outcome).1 = outcomeStore active ports entry.1 outcome :=
  inverseStoreRecord_store (operations := BitWord.model) (services := services)
    ports entry.1 outcome

private lemma actual_inverse_column_action (basis : (ctx.register.prod Reference).Index) :
    let digit := (bankCoordinates ports.wires ports.qubits basis.1).1
    PointColumnAction
      ((certified_window_inverse ports services environment Reference state).operator
        entry outcome) basis (clearMeasuredDigit ports Reference basis)
      (measuredWindowScalar ports entry.1 outcome digit) :=
  measured_inverse_column ports Reference entry.1 outcome basis

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
