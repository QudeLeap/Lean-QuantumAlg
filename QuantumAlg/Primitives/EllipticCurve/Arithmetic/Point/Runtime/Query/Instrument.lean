/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.LocalInstrument
import all QuantumAlg.Core.Execution.Instrument.Recorded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Division.Parameters

/-! # Full local instruments of the literal runtime queries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
namespace DivisionParameters

noncomputable section

open Execution EncodedBit.WindowLookup

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (query : DivisionParameters w ctx) (occurrence : Fin 6)

private abbrev originalQueryCode : Circuit
    (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false :=
  circuit w query.stream query.highRemaining query.lowWidth query.bounded query.fits
    query.sameWires query.frame.arrays (query.feedback.queryOutput (Nat.le_succ w))
    query.feedback.queryMask query.feedback.parity query.feedback.temporary occurrence

/-- Every actual runtime query retains the full original recorded path and local Kraus matrix. -/
def queryInstrument
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    Instrument (originalQueryCode (services := services) query occurrence)
      (query.Outcome services) environment :=
  let parameters := storedParameters w query.stream query.highRemaining query.lowWidth
    query.bounded query.fits query.sameWires query.frame.arrays
    (query.feedback.queryOutput (Nat.le_succ w)) query.feedback.queryMask
    query.feedback.parity query.feedback.temporary occurrence
  let body := nativeBody w query.stream query.highRemaining query.lowWidth query.bounded
    query.fits query.sameWires occurrence
  parameters.instrument body environment

/-- The actual identity embedding changes only the allocation permission. -/
def embeddedQueryInstrument
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    Instrument (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
      (originalQueryCode (services := services) query occurrence))
      (query.Outcome services) environment :=
  (queryInstrument query occurrence environment).embedIdentity

end

end DivisionParameters
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
