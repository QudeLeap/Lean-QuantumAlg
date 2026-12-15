/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ChronologicalPhaseColumn

/-! # Advance one actual raw column on a paid retained record. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def ScheduledPathProtectedReads {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (original paid : Store ctx) : Prop :=
  ∀ coordinate : BitPosition width,
    coordinate.1 ≠ ports.stream ∨ coordinate.2.val < ports.start →
    paid.read (.storage (ports.results coordinate).toCStorageRef) =
      original.read (.storage (ports.results coordinate).toCStorageRef)

private lemma scheduled_path_retained_phase_record
    {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (original paid returned : Store ctx)
    (outcome digit : Bits active) (source : Branch width)
    (emitted : returned = outcomeStore active ports paid outcome)
    (preserved : ScheduledPathProtectedReads ports original paid)
    (selected : FourierPrefixExtension ports (pairedSourceWord width source ports.stream) digit) :
    RetainedPhaseRecord ports original paid returned outcome digit source :=
  @RetainedPhaseRecord.mk ctx width active ports original paid returned outcome digit source
    emitted preserved selected

private def ScheduledPathRawColumnPhase
    {ctx : RuntimeCtx .quantum} {width active : Nat} {R : Register}
    (ports : Ports ctx width active) (lengths : RetainedWindowLengths ports)
    (original returned : Store ctx) (source : Branch width)
    (operator : HilbertOperator R) (ahead after : R.Index) (arithmetic : ℂ) : Prop :=
  let first := commonRetainedPhase ports.results lengths.before lengths.beforeBound original source
  let last := commonRetainedPhase ports.results lengths.after lengths.afterBound returned source
  ColumnPhaseLaw operator ahead after arithmetic first last

private lemma retry_scheduled_path_raw_column
    {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (lengths : RetainedWindowLengths ports)
    (Reference : Register) (raw : HilbertOperator (ctx.register.prod Reference))
    (original paid returned : Store ctx) (outcome digit : Bits active) (source : Branch width)
    (emitted : returned = outcomeStore active ports paid outcome)
    (preserved : ScheduledPathProtectedReads ports original paid)
    (selected : FourierPrefixExtension ports (pairedSourceWord width source ports.stream) digit)
    (ahead native after : (ctx.register.prod Reference).Index) (arithmetic : ℂ)
    (column : MeasuredColumnLabel ports Reference raw paid outcome digit ahead native after
      arithmetic) :
    ScheduledPathRawColumnPhase ports lengths original returned source raw ahead after arithmetic :=
  let record := scheduled_path_retained_phase_record ports original paid returned outcome digit
    source emitted preserved selected
  measured_chronological_phase_column ports Reference raw original paid returned outcome digit
    source ahead native after arithmetic lengths record column

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
