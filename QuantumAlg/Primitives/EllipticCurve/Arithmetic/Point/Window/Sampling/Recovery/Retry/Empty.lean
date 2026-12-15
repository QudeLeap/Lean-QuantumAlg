/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-! # Actual optional scalar output when the configured window count is zero -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private abbrev retryOutputShape (scalarWidth : Nat) :=
  CShape.option (.unsignedWord (scalarWidth + 4))

private abbrev retryOutputContext (ctx : RuntimeCtx .quantum) (scalarWidth : Nat) :=
  ctx.addRetained ctx.canonicalFreshKey (retryOutputShape scalarWidth) ctx.canonicalFreshKey_fresh

private def retryOutputRef (ctx : RuntimeCtx .quantum) (scalarWidth : Nat) :
    CWriteRef (retryOutputContext ctx scalarWidth) (retryOutputShape scalarWidth) :=
  .retainedHead ctx ctx.canonicalFreshKey (retryOutputShape scalarWidth) ctx.canonicalFreshKey_fresh

private def retainRetryOutput (services : ClassicalOracleModel)
    (ctx : RuntimeCtx .quantum) (scalarWidth : Nat) :
    Circuit (StoredWordInput.model services) ctx (retryOutputContext ctx scalarWidth) :=
  .retain (model := StoredWordInput.model services) ctx ctx.canonicalFreshKey
    (retryOutputShape scalarWidth) ctx.canonicalFreshKey_fresh

/-- Zero quantum attempts retain only the actual empty result at the original caller. -/
private def emptyRetryRun (services : ClassicalOracleModel)
    (ctx : RuntimeCtx .quantum) (scalarWidth : Nat) :
    AlgorithmRun (StoredWordInput.model services) ctx
      (retryOutputContext ctx scalarWidth) (retryOutputShape scalarWidth) :=
  ⟨retainRetryOutput services ctx scalarWidth,
    Output.all _ (.read (.storage (retryOutputRef ctx scalarWidth).toCStorageRef))⟩

private lemma emptyRetryRun_output (services : ClassicalOracleModel)
    (ctx : RuntimeCtx .quantum) (scalarWidth : Nat) (store : Store ctx) :
    (emptyRetryRun services ctx scalarWidth).output.eval
        (store.pushRetained ctx.canonicalFreshKey (retryOutputShape scalarWidth)
          ctx.canonicalFreshKey_fresh) = .optionNone :=
  Store.read_pushRetained_head store ctx.canonicalFreshKey (retryOutputShape scalarWidth)
    ctx.canonicalFreshKey_fresh

private lemma emptyRetryRun_execute (services : ClassicalOracleModel)
    (ctx : RuntimeCtx .quantum) (scalarWidth : Nat)
    (environment : (StoredWordInput.model services).Environment)
    {Reference : Register}
    (state : ExecutionState (Store ctx × services.HiddenState) (ctx.register.prod Reference)) :
    (emptyRetryRun services ctx scalarWidth).execute environment Reference state =
      state.mapClassical (fun entry =>
        (entry.1.pushRetained ctx.canonicalFreshKey (retryOutputShape scalarWidth)
          ctx.canonicalFreshKey_fresh, (entry.2, (entry.1, ())))) := by
  simp only [AlgorithmRun.execute, emptyRetryRun, retainRetryOutput, Circuit.execute_retain,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1

/-- The observed output is certainly empty, with the caller and reference preserved. -/
private lemma emptyRetryRun_distribution (services : ClassicalOracleModel)
    (ctx : RuntimeCtx .quantum) (scalarWidth : Nat)
    (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} (input : OracleInput services ctx Reference) :
    (emptyRetryRun services ctx scalarWidth).outputDistribution environment input =
      PMF.pure .optionNone := by
  let run := emptyRetryRun services ctx scalarWidth
  let record : Store ctx × services.HiddenState → run.Record := fun entry =>
    (entry.1.pushRetained ctx.canonicalFreshKey (retryOutputShape scalarWidth)
      ctx.canonicalFreshKey_fresh, (entry.2, (entry.1, ())))
  have records : run.executionDistribution environment input =
      (input.state.toPMF input.normalized).map record := by
    have exactDistribution : run.executionDistribution environment input =
        (input.state.mapClassical record).toPMF
          (input.state.mapClassical_normalized input.normalized record) := by
      apply PMF.ext
      intro entry
      refine congrArg (fun executed : ExecutionState run.Record
        ((retryOutputContext ctx scalarWidth).register.prod Reference) =>
          ENNReal.ofReal (executed.block entry).mass)
        ((emptyRetryRun_execute services ctx scalarWidth environment input.state).trans ?_)
      congr 1
      exact Subsingleton.elim _ _
    exact exactDistribution.trans (ExecutionState.toPMF_mapClassical input.state
      input.normalized record)
  rw [AlgorithmRun.outputDistribution, records, PMF.map_comp]
  have readRecord : run.result ∘ record =
      Function.const (Store ctx × services.HiddenState) .optionNone :=
    funext fun entry => emptyRetryRun_output services ctx scalarWidth entry.1
  rw [readRecord, PMF.map_const]

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
