/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Cycle
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Ambient
public import QuantumAlg.Util.Real.LogCeiling
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Scalar
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Specification
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
public import QuantumAlg.Core.Algorithm.Solves

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint

/-! # The actual borrowed-input execution for the declared binary group geometry -/

namespace QuantumAlg.FiniteCyclicDLP.BinaryEndpoint

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The binary query and the finite group and word services granted to the solver. -/
@[expose] public def model (P : KnownOrderProblem G) : ExecutionModel :=
  Binary.Runtime.Geometry.model (Binary.Runtime.Geometry.ofProblem P) G

/-- The borrowed order, generator and target are live in the caller store. -/
@[expose] public def callerContext (P : KnownOrderProblem G) : RuntimeCtx .quantum :=
  Binary.Runtime.inputContext (Binary.Runtime.Geometry.ofProblem P) G

/-- The returned store retains the borrowed inputs, sample cells and optional residue. -/
@[expose] public def returnedContext (P : KnownOrderProblem G) : RuntimeCtx .quantum :=
  Binary.Runtime.resultContext (Binary.Runtime.Geometry.ofProblem P) G

/-- Admitted callers supply the actual operands of the declared interpreted group instance. -/
@[expose] public def sourceInputAdmitted (P : KnownOrderProblem G)
    (environment : (model P).Environment)
    (state : ExecutionState (Store (callerContext P)) (callerContext P).register) : Prop :=
  Binary.Runtime.InputAdmitted (Binary.Runtime.Geometry.ofProblem P) P environment state

/-- Only the public geometry selects this stored candidate. The program reads its operands. -/
@[expose] public def algorithm (P : KnownOrderProblem G) :
    Algorithm (model P) (callerContext P) (returnedContext P)
      (.option (.unsignedWord (OrderPreparation.width P))) :=
  Binary.Runtime.algorithm (Binary.Runtime.Geometry.ofProblem P) G
    (Binary.Runtime.Geometry.ofProblem_fits P)

end

end QuantumAlg.FiniteCyclicDLP.BinaryEndpoint
