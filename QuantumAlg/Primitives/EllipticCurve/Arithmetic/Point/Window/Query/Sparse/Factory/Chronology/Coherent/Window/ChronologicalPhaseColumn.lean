/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.AdvancePhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PhysicalSuccessor
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # The same complete measured operator advances its native row and affine label -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private structure MeasuredColumnLabel {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register)
    (operator : HilbertOperator (ctx.register.prod Reference)) (paid : Store ctx)
    (outcome digit : Bits active) (start prior next : (ctx.register.prod Reference).Index)
    (arithmetic : ℂ) : Prop where
  actualDigit : (bankCoordinates ports.wires ports.qubits prior.1).1 = digit
  actualLabel : clearMeasuredDigit ports Reference prior = next
  measured : PointColumnAction operator start (clearMeasuredDigit ports Reference prior)
    (arithmetic * measuredWindowScalar ports paid outcome
      (bankCoordinates ports.wires ports.qubits prior.1).1)

private lemma measured_chronological_phase_column {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active) (Reference : Register)
    (operator : HilbertOperator (ctx.register.prod Reference))
    (original paid returned : Store ctx) (outcome digit : Bits active)
    (source : Branch total) (start prior next : (ctx.register.prod Reference).Index)
    (arithmetic : ℂ) (lengths : RetainedWindowLengths ports)
    (record : RetainedPhaseRecord ports original paid returned outcome digit source)
    (geometry : MeasuredColumnLabel ports Reference operator paid outcome digit start prior next
      arithmetic) :
    ColumnPhaseLaw operator start next arithmetic
      (commonRetainedPhase ports.results lengths.before lengths.beforeBound original source)
      (commonRetainedPhase ports.results lengths.after lengths.afterBound returned source) := by
  have column := actual_readout_column_with_label ports Reference operator paid outcome digit
    start prior next arithmetic geometry.actualDigit geometry.actualLabel geometry.measured
  have advances := advance_retained_phase ports original paid returned outcome digit source
    lengths record
  exact column_phase_of_measured_readout operator start next arithmetic _ _ _ column advances

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
