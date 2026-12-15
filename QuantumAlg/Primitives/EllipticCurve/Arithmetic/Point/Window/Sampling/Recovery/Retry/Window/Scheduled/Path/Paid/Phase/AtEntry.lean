/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Operator.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Store

/-! # Use the same original entry and measured outcome for both scheduled transports. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private lemma scheduled_path_paid_phase_at_entry
    {ctx : RuntimeCtx .quantum} {width active : Nat} {Entry Mask : Type}
    (ports : Ports ctx width active) (capacity : Nat) (position : Fin (completedWindowCount width))
    (cuts : ScheduledPhasePorts capacity position ports) (Reference : Register)
    {operator : Entry → Mask × Bits active → HilbertOperator (ctx.register.prod Reference)}
    {returned : Entry → Mask × Bits active → Store ctx}
    (operators : PathKernelOperatorTransport operator)
    (stores : ScheduledPaidStoreReadback returned)
    (entry : Entry) (mask : Mask × Bits active) (original : Store ctx)
    (digit : Bits active) (source : Branch width)
    (write : stores.writeOutcome (stores.paid entry mask) mask =
      outcomeStore active ports (stores.paid entry mask) mask.2)
    (preserved : ScheduledPathProtectedReads ports original (stores.paid entry mask))
    (selected : FourierPrefixExtension ports (pairedSourceWord width source ports.stream) digit)
    (ahead native after : (ctx.register.prod Reference).Index) (arithmetic : ℂ)
    (column : MeasuredColumnLabel ports Reference (operators.raw entry mask)
      (stores.paid entry mask) mask.2 digit ahead native after arithmetic) :
    ScheduledPathCutPhase ports.results position.val original (returned entry mask) source
      (operator entry mask) ahead after arithmetic := by
  let lengths := window_phase_lengths_at_cut capacity position ports cuts
  let emitted := (stores.scheduled_emitted entry mask).trans write
  let raw := retry_scheduled_path_raw_column ports lengths Reference (operators.raw entry mask)
    original (stores.paid entry mask) (returned entry mask) mask.2 digit source emitted preserved
    selected ahead native after arithmetic column
  exact scheduled_path_phase_at_cut_of_raw ports capacity position cuts original
    (returned entry mask)
    source (operators.raw entry mask) (operator entry mask)
    (operators.agrees entry mask) ahead after
    arithmetic raw

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
