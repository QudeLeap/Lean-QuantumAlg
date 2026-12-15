/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Schedule.Ports

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped.Window.Table
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range

/-! # Fixed-query execution on every original chronological runtime window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution EncodedBit
open Arithmetic.Point.Window.Sampling (WindowIndex)

variable {ctx : RuntimeCtx .quantum} {w rowCount total : Nat}
  (bank : RuntimeWindowBank ctx w rowCount) (positive : 0 < w)
  (services : ClassicalOracleModel) (row : Fin rowCount) (index : WindowIndex total)

private def scopedRuntimeWindowAtIndex :
    Circuit (StoredWordInput.model services) (WindowResultContext ctx total)
      (WindowResultContext ctx total) :=
  let ports := indexedRuntimePorts bank index
  let retained := bank.withResults (scheduleResultCount total)
  let paid := scopedRuntimeWindowBankCode retained services row index.stream
    (index.queryHighRemaining w) (index.queryLowWidth w) (index.queryAddressBound w)
    (index.queryUnary_fits w positive)
  resetAndReadRuntimeWindow services ports (scheduledResetPort ctx total) paid

private lemma scoped_runtime_window_at_index_same_store
    (environment : (StoredWordInput.model services).Environment) :
    RuntimeSameStore (ctx := WindowResultContext ctx total) (services := services) environment
      (scopedRuntimeWindowAtIndex bank positive services row index)
      (runtimeWindowAtIndex bank positive services row index) := by
  let ports := indexedRuntimePorts bank index
  let retained := bank.withResults (scheduleResultCount total)
  let reset := scheduledResetPort ctx total
  have paid := scoped_runtime_window_bank_same_store retained services row index.stream
    (index.queryHighRemaining w) (index.queryLowWidth w) (index.queryAddressBound w)
    (index.queryUnary_fits w positive) environment
  have combined := reset_and_read_runtime_window_same_store services ports reset environment paid
  have original := runtime_window_at_index_chronology bank positive services row index
  exact (congrArg (fun code : Circuit (StoredWordInput.model services)
    (WindowResultContext ctx total) (WindowResultContext ctx total) =>
    RuntimeSameStore environment (scopedRuntimeWindowAtIndex bank positive services row index)
      code) original).mpr combined

private lemma scoped_runtime_index_sequence_same_store
    (environment : (StoredWordInput.model services).Environment)
    (count : Nat) (order : Fin count → WindowIndex total) (rowAt : Fin count → Fin rowCount) :
    RuntimeSameStore (ctx := WindowResultContext ctx total) (services := services) environment
      (Circuit.forRange count fun i => scopedRuntimeWindowAtIndex bank positive services
        (rowAt i) (order i))
      (Circuit.forRange count fun i => runtimeWindowAtIndex bank positive services
        (rowAt i) (order i)) :=
  Circuit.forRange_sameStore environment count
    (fun i => scopedRuntimeWindowAtIndex bank positive services (rowAt i) (order i))
    (fun i => runtimeWindowAtIndex bank positive services (rowAt i) (order i))
    (fun i => scoped_runtime_window_at_index_same_store bank positive services (rowAt i) (order i)
      environment)

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
