/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Paid.Size
import all QuantumAlg.Core.Execution.Preparation.Resources

/-!
# Actual single-bank preparation and paid coordinate-loading costs

The same paid G5 prefix retains every stored branch. The one physical Window
preparation counts every system once, and the coordinate loader pays all its
bit copies and actual selected X gates. These are initial-stage costs rather
than the complete point/window budget.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

variable (base : RuntimeCtx .quantum) (w scalarWidth baseCount : Nat)
  (empty : base.quantumWires = []) (services : ClassicalOracleModel)

/-- This is exactly the existing paid child after that same one prepared bank. -/
def loader : Circuit (StoredWordInput.model services)
    (context base w scalarWidth baseCount empty) (context base w scalarWidth baseCount empty) :=
  Initialization.Stored.code (bank base w scalarWidth baseCount empty) (layout w)
    (Initialization.Prepared.positions (classicalCtx base w scalarWidth baseCount) w (layout w)
      (bankKey base w scalarWidth baseCount)
      (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
      (bank_disjoint base w scalarWidth baseCount empty))
    (Initialization.Prepared.placement (classicalCtx base w scalarWidth baseCount) w (layout w)
      (bankKey base w scalarWidth baseCount)
      (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
      (bank_disjoint base w scalarWidth baseCount empty))
    (Initialization.Prepared.input (classicalCtx base w scalarWidth baseCount) w (layout w)
      (bankKey base w scalarWidth baseCount)
      (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
      (bank_disjoint base w scalarWidth baseCount empty) (sourceX base w scalarWidth baseCount))
    (Initialization.Prepared.input (classicalCtx base w scalarWidth baseCount) w (layout w)
      (bankKey base w scalarWidth baseCount)
      (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
      (bank_disjoint base w scalarWidth baseCount empty) (sourceY base w scalarWidth baseCount))
    services

/-- Every copied bit, binary arm, native gate and real workspace node contributes to size. -/
lemma loader_size : (loader base w scalarWidth baseCount empty services).size = 18 * w + 6 := by
  change (Gate.ClassicalMask.paidCode _ _ .empty services).size = _
  rw [Gate.ClassicalMask.paidCode_size]
  omega

/-- The one preparation leaf and its outer sequence remain in the complete initializer size. -/
lemma prepareAndLoad_size :
    (prepareAndLoad base w scalarWidth baseCount empty services).size = 18 * w + 8 := by
  change 1 + 1 + (loader base w scalarWidth baseCount empty services).size = _
  rw [loader_size]
  omega

/-- All G5 branches and every complete initialization subtree contribute independently of data. -/
lemma code_size
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth)) :
    (code base w scalarWidth baseCount empty services input).size =
      1216 * scalarWidth + 9060 * baseCount + 18 * w + 806 := by
  change 1 + (SmallOrder.Preparation.code (model := StoredWordInput.model services)
    baseCount input).size + (prepareAndLoad base w scalarWidth baseCount empty services).size = _
  rw [SmallOrder.Preparation.code_size, prepareAndLoad_size]
  omega

/-- The whole initial bank is prepared once before the actual paid coordinate copies and gates. -/
lemma prepareAndLoad_events
    (path : (prepareAndLoad base w scalarWidth baseCount empty services).Path) :
    (prepareAndLoad base w scalarWidth baseCount empty services).eventTrace path =
      List.replicate (Window.encoding w).width
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) ++
      (loader base w scalarWidth baseCount empty services).eventTrace path.2 := by
  change ZeroPreparation.eventTrace AlgorithmGate.model .empty (layout w).toQuantum
    BitWord.model services ++ _ = _
  rw [ZeroPreparation.zeroPreparation_uniform_trace AlgorithmGate.model .empty
    (layout w).toQuantum 2 (fun _ => rfl) BitWord.model services]
  rfl

/-- The very same G5 run precedes the single physical bank and full paid loader path. -/
lemma code_events
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth))
    (path : (code base w scalarWidth baseCount empty services input).Path) :
    (code base w scalarWidth baseCount empty services input).eventTrace path =
      (SmallOrder.Preparation.code (model := StoredWordInput.model services)
        baseCount input).eventTrace path.1 ++
      (List.replicate (Window.encoding w).width
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) ++
        (loader base w scalarWidth baseCount empty services).eventTrace path.2.2) := by
  change _ ++ (prepareAndLoad base w scalarWidth baseCount empty services).eventTrace path.2 = _
  rw [prepareAndLoad_events]

/-- All two-word input bits pay classical copies; only the actual selected X gates are charged. -/
lemma loader_resourcePool (path : (loader base w scalarWidth baseCount empty services).Path) :
    ∃ selected ≤ w + w,
      (loader base w scalarWidth baseCount empty services).resourcePool path =
        (w + w) • ResourcePool.singleton (model := StoredWordInput.model services)
          (.classicalOperation (.bit .copy)) +
        selected • ResourcePool.singleton (model := StoredWordInput.model services)
          (.gate .singleQubit) := by
  apply Gate.ClassicalMask.WordPair.code_resourcePool

/-- Actual parallel target gates retain the existing one-layer quantum-time allowance. -/
lemma loader_quantumTime_le (path : (loader base w scalarWidth baseCount empty services).Path) :
    (loader base w scalarWidth baseCount empty services).quantumTime path ≤ 1 := by
  apply Gate.ClassicalMask.WordPair.code_quantumTime_le

/-- Each actual copied input bit remains in the sequential classical-operation depth. -/
lemma loader_classicalDepth (path : (loader base w scalarWidth baseCount empty services).Path) :
    (loader base w scalarWidth baseCount empty services).depth
      Resource.Event.classicalOperationWeight path = w + w := by
  apply Gate.ClassicalMask.WordPair.code_classicalDepth

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
