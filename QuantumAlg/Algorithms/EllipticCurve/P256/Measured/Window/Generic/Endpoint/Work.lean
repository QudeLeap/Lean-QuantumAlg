/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Domain
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.Work.Supported
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources

/-! # Classical work on the actual three-attempt P-256 endpoint -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

private lemma weighted_work_le {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post true) (path : code.Path) {limit : Nat}
    (bound : Circuit.PathMetric.classicalWork.charge code path ≤ limit) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (code.resourcePool path) ≤ limit := bound

attribute [local irreducible] Circuit.resourcePool Circuit.PathMetric.classicalWork

/-- Every syntactic path is charged even when it takes the small-order scan. -/
lemma endpoint_all_path_work (path : endpointRun.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (endpointRun.code.resourcePool path) ≤ 19553159270 :=
  weighted_work_le endpointRun.code path
    (p256ScopedRetryRun_three_classical_operations endpointPre endpointEmpty .empty
      endpointInput path)

/-- On the canonical borrowed record the paid test selects the large-order branch.
All preparation, table construction, measured queries, verification and cleanup are charged. -/
lemma endpoint_supported_work (I : DomainParameters.PublicKeyInstance)
    (environment : endpointModel.Environment) {R : Register}
    (supplied : OracleInput .empty endpointPre R)
    (valid : endpointDomain I supplied.caller.localState) (path : endpointRun.code.Path)
    (supported : endpointRun.Supports environment R supplied.state path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (endpointRun.code.resourcePool path) ≤ 11207059395 :=
  weighted_work_le endpointRun.code path
    (p256ScopedRetryRun_supported_classical_operations endpointPre endpointEmpty .empty
      endpointInput
      (environment := environment) (p256InputWitness I) supplied.state
      (endpoint_joint_valid I supplied valid) (lt_of_not_ge (p256_input_large I)) path supported)

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
