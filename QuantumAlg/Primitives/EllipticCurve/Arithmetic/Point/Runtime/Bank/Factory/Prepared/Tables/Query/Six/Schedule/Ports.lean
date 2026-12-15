/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window

/-! # Place the scheduled reset and readout ports on the original runtime window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution EncodedBit
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumFourierTransform.Semiclassical.Window

private abbrev indexedRuntimePorts {ctx : RuntimeCtx .quantum} {w rowCount total : Nat}
    (bank : RuntimeWindowBank ctx w rowCount)
    (index : Arithmetic.Point.Window.Sampling.WindowIndex total) :=
  runtimeReadoutPorts (bank.withResults (scheduleResultCount total)) index.stream index.start
    (index.queryAddressBound w) (scheduled_window_within index w) (retainedWindowResults ctx total)
    (retainedWindowResults_distinct ctx total)

private lemma runtime_window_at_index_chronology {ctx : RuntimeCtx .quantum}
    {w rowCount total : Nat} (bank : RuntimeWindowBank ctx w rowCount) (positive : 0 < w)
    (services : ClassicalOracleModel) (row : Fin rowCount)
    (index : Arithmetic.Point.Window.Sampling.WindowIndex total) :
    let ports := indexedRuntimePorts bank index
    let retained := bank.withResults (scheduleResultCount total)
    let paid := runtimeWindowBankCode retained services row index.stream
      (index.queryHighRemaining w) (index.queryLowWidth w) (index.queryAddressBound w)
      (index.queryUnary_fits w positive)
    runtimeWindowAtIndex bank positive services row index =
      (runtimeResetCode ports (scheduledResetPort ctx total) services).seq
        (paid.seq (liftedInverse ports)) := rfl

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
