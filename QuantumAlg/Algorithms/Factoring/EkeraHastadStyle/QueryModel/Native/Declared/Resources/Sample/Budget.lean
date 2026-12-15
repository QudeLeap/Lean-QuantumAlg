/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Core.Execution.Preparation.Resources
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage

/-! # Independent original EH preparation and member budgets -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

variable {N : Nat}

/-- One zero-preparation coordinate for each system in the original bank. -/
def preparationEventBudget (N : Nat) : ResourcePool (model N) :=
  ShortDLP.totalQubits (Native.parameters N) •
    ResourcePool.singleton (model := model N) (.preparation (2 : ℕ+))

/-- The fixed original member has a Hadamard word, one group query and two inverse QFTs. -/
def memberEventBudget (N : Nat) : ResourcePool (model N) :=
  (ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventCost BitWord.model .empty +
    (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
      (ShortDLP.DeclaredStage.readout N (Native.parameters N)).eventCost BitWord.model .empty) +
    (measurementBits N • ResourcePool.singleton (model := model N) (.measurement (2 : ℕ+)) +
      ResourcePool.singleton (model := model N)
        (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N)))))

/-- The independent one-shot allowance includes the real preparation of the whole bank. -/
def sampleEventBudget (N : Nat) : ResourcePool (model N) :=
  preparationEventBudget N + memberEventBudget N

/-- Independent fresh systems prepare in one parallel layer, including the empty case. -/
def preparationDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  if ShortDLP.totalQubits (Native.parameters N) = 0 then 0
  else duration (.preparation (2 : ℕ+))

/-- The primitive dependency expressions retain the two parallel inverse Fourier words. -/
def memberDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  DepthExpr.depthEval duration
    (.seq ((ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventDepth BitWord.model .empty)
      (.seq (.atom (.oracle .groupOperation))
        ((ShortDLP.DeclaredStage.readout N (Native.parameters N)).eventDepth
          BitWord.model .empty))) +
    (measurementBits N * duration (.measurement (2 : ℕ+)) +
      duration (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N)))))

/-- Preparation precedes the complete original member and its actual terminal instructions. -/
def sampleDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  preparationDuration N duration + memberDuration N duration

private lemma parallel_replicate_depth {Event : Type} (duration : Event → Nat)
    (event : Event) (count : Nat) :
    DepthExpr.depthEval duration ((List.replicate count event).foldr
      (fun item depth => DepthExpr.tensor (.atom item) depth) .id) =
        if count = 0 then 0 else duration event := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, List.foldr_cons, DepthExpr.depthEval, ih,
        Nat.succ_ne_zero, ↓reduceIte]
      split <;> simp

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

/-- Actual zero preparation emits the dimension-two allowance on every path. -/
lemma declaredSample_prepare_resourcePool (path : (prepare base noQuantum N).Path) :
    (prepare base noQuantum N).resourcePool path = preparationEventBudget N := by
  exact ZeroPreparation.zeroPreparation_uniform_cost AlgorithmGate.model
    (ShortDLP.declaredModel N (Native.parameters N)) (Native.layout N) 2
    (fun _ => rfl) BitWord.model .empty

/-- The real preparation dependency is one parallel layer for every nonempty bank. -/
lemma declaredSample_prepare_depth (duration : Resource.Event (model N) → Nat)
    (path : (prepare base noQuantum N).Path) :
    (prepare base noQuantum N).depth duration path =
      preparationDuration N duration := by
  change DepthExpr.depthEval duration
    (ZeroPreparation.eventDepth AlgorithmGate.model
      (ShortDLP.declaredModel N (Native.parameters N)) (Native.layout N) BitWord.model .empty) = _
  rw [ZeroPreparation.eventDepth,
    ZeroPreparation.zeroPreparation_uniform_trace AlgorithmGate.model
      (ShortDLP.declaredModel N (Native.parameters N)) (Native.layout N) 2
      (fun _ => rfl) BitWord.model .empty]
  exact parallel_replicate_depth duration _ _

/-- The complete final bank contains both actual measurement representations. -/
lemma declaredSample_context_residentSpace :
    (Native.context base noQuantum N).residentSpace =
      SpacePool.ofShape (.bits (measurementBits N)) +
        measurementBits N • SpacePool.ofShape (.finite 2) +
          SpacePool.ofQuantumLayout (Native.layout N) + base.residentSpace := by
  simp only [Native.context, RuntimeCtx.residentSpace_addRetained, Native.cellsContext,
    MeasurementCells.context_residentSpace, Native.bankContext,
    RuntimeCtx.residentSpace_addOwnedLayout, add_assoc]

/-- Every new cell is owned while all caller auxiliary roles retain their original meaning. -/
lemma declaredSample_context_auxiliarySpace :
    (Native.context base noQuantum N).auxiliarySpace =
      SpacePool.ofShape (.bits (measurementBits N)) +
        measurementBits N • SpacePool.ofShape (.finite 2) +
          SpacePool.ofQuantumLayout (Native.layout N) + base.auxiliarySpace := by
  simp only [Native.context, RuntimeCtx.auxiliarySpace_addRetained, Native.cellsContext,
    MeasurementCells.context_auxiliarySpace, Native.bankContext,
    RuntimeCtx.auxiliarySpace_addOwnedLayout, add_assoc]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
