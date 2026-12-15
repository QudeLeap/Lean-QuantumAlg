/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Locality.Reset

/-! # Reference actions across the actual word reset and its same-cell outcomes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma forRange_reference_natural
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (count : Nat)
    (body : Fin count → Circuit (.quantum gates oracles operations services) ctx ctx false)
    (natural : ∀ index, ReferenceNatural (body index) environment) :
    ReferenceNatural (Circuit.forRange count body) environment := by
  induction count with
  | zero =>
      intro Reference operator History _ state
      simp only [Circuit.forRange, Circuit.execute_id]
      exact classical_unitary _ _ _
  | succ count ih =>
      exact (natural 0).seq
        (ih (fun index => body index.succ) (fun index => natural index.succ))

private lemma actual_window_reset_reference_natural
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active)
    (scratch : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) :
    ReferenceNatural (actualWindowResetCode ports scratch services) environment := by
  apply ReferenceNatural.embed_identity
  apply forRange_reference_natural environment active
  intro index Reference operator History _ state
  exact window_sourceReset_reference_unitary (ports.wires index)
    (QubitReadouts.outputAt _ (ports.qubits index) scratch)
    (QuditShift.qubitRealizations _ _ (ports.qubits index) .empty) environment
    Reference operator state

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
