/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.Work
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Supported
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources.Cardinality
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources

/-! # The supported classical bound on the common 2052-bit run -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

open Circuit.PathMetric

local instance {α : Type} : DecidableEq α := Classical.decEq α

lemma large_card (model : ExecutionModel) [BitWord.Selected model] :
    (SmallOrder.Preparation.largeEnvelope model 256 256 16).card ≤ 8006174 :=
  SmallOrder.Preparation.largeEnvelope_card_le model 256 256 16

attribute [local irreducible] Circuit.resourcePool classicalWork
  SmallOrder.Preparation.largeEnvelope SmallOrder.Preparation.code

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))
  {environment : (StoredWordInput.model services).Environment} {Reference : Register}

/-- All three attempts are paid even when the actual supported path stops early. The only
excluded charge is the small scan, which cannot run on these input blocks. -/
lemma p256ScopedRetryRun_supported_classical_operations
    (witness : Input.Witness 256 256)
    (state : ExecutionState (Store base × services.HiddenState)
      (Register.prod base.register Reference))
    (valid : ∀ value, 0 < (state.block value).mass → Input.valid witness (value.1.read input))
    (large : SmallOrder.cutoff 256 < witness.instanceData.subgroupOrder)
    (path : (p256ScopedRetryRun base empty services input 3).code.Path)
    (supported : (p256ScopedRetryRun base empty services input 3).Supports
      environment Reference state path) :
    classicalWork.charge (p256ScopedRetryRun base empty services input 3).code path ≤
      11207059395 :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.work_supported
    base 256 256 empty SparseInstance.parameters p256_width p256_odd p256_nontrivial services
    p256ScopedReflection input 2 (environment := environment) (Reference := Reference)
    (limit := 8006174) (suffix := 11199053221)
    (p256ScopedRetryRun_work_after_decision base empty services input)
    (large_card (StoredWordInput.model services)) witness state valid large path supported

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
