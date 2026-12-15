/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Cardinality
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Accounting.Events
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources.Cardinality
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Semantics
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Event ledger for checking a nearest candidate on the two borrowed points -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

open Execution WindowTables.Accounting
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity : Nat}

private def andAllowance (model : ExecutionModel) [BitWord.Selected model] : ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.bit .and)))

/-- Both original Boolean checks follow the paid scalar multiplication and comparison. -/
def storedCheckerEnvelope (model : ExecutionModel) [BitWord.Selected model] (width capacity : Nat) :
    ResourcePool model :=
  Nearest.Shared.singleExposureEnvelope model (capacity + 1) (capacity + 4) +
    (ScalarMul.Native.Runtime.Input.envelope model width (capacity + 4) +
      (PointEquality.coreEnvelope model width + (andAllowance model + andAllowance model)))

private lemma conjunction_pool (read : CInputRef ctx .bit) (out : CWriteRef ctx .bit)
    (path : (BitWord.instruction (execution := model) (conjunctionOp read out)).Path) :
    (BitWord.instruction (execution := model) (conjunctionOp read out)).resourcePool path =
      andAllowance model := by
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (conjunctionOp read out)).eventTrace path) = _
  rw [BitWord.bitWord_instruction_eventTrace]
  rfl

/-- All coordinates refer to the original stored order, sample and candidate destinations. -/
lemma stored_checker_pool_le
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (path : (recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted).Path) :
    (recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted).resourcePool path ≤
        storedCheckerEnvelope model width capacity := by
  let order := EllipticCurve.Input.orderRef input
  let recover := Nearest.storedSingleIntoCells (model := model) order sample
    inverseSuccess candidate reconstruction
  let multiplied := ScalarMul.Native.Runtime.Input.into (model := model) input
    (.storage candidate.toCStorageRef) scalarResult
  let comparison := PointEquality.Native.compareInto (model := model)
    (.storage scalarResult.toCStorageRef) (EllipticCurve.Input.targetRef input) accepted
  let confirm := BitWord.instruction (execution := model)
    (conjunctionOp (.storage inverseSuccess.toCStorageRef) accepted)
  let check := BitWord.instruction (execution := model)
    (conjunctionOp (.storage reconstruction.toCStorageRef) accepted)
  exact seq_pool_le recover (multiplied.seq (comparison.seq (confirm.seq check))) _ _ path
    (Nearest.Shared.singleIntoCells_pool_le order sample inverseSuccess candidate
      reconstruction path.1)
    (seq_pool_le multiplied (comparison.seq (confirm.seq check)) _ _ path.2
      (ScalarMul.Native.Runtime.Input.into_pool_le input (.storage candidate.toCStorageRef)
        scalarResult path.2.1)
      (seq_pool_le comparison (confirm.seq check) _ _ path.2.2
        (PointEquality.Native.compareInto_resourcePool _ _ _ path.2.2.1).le
        (seq_pool_le confirm check _ _ path.2.2.2
          (conjunction_pool (.storage inverseSuccess.toCStorageRef) accepted path.2.2.2.1).le
          (conjunction_pool (.storage reconstruction.toCStorageRef) accepted path.2.2.2.2).le)))

/-- All candidate bits, including the four high bits, contribute addition pairs. -/
def storedCheckerCost (w s : Nat) : Nat := 36 * (s + 4) + 107 +
  (1 + (2 + (s + 4) * (2 * (30 * w + 148))) + (8 + (1 + 1)))

lemma storedCheckerEnvelope_card_le (model : ExecutionModel) [BitWord.Selected model]
    (w s : Nat) : (storedCheckerEnvelope model w s).card ≤ storedCheckerCost w s := by
  have raw := Nearest.Shared.singleExposureEnvelope_card_le model (s + 1) (s + 4)
  have cost := Add.Native.Runtime.additionEnvelope_card_le model w
  have product := Nat.mul_le_mul_left (s + 4) (Nat.add_le_add cost cost)
  rw [← two_mul (30 * w + 148)] at product
  simp only [storedCheckerEnvelope,
    ScalarMul.Native.Runtime.Input.envelope, ScalarMul.Native.Runtime.scalarEnvelope,
    ResourcePool.scale, Multiset.card_add, Multiset.card_nsmul]
  exact Nat.add_le_add raw (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1)
    (Nat.add_le_add (Nat.le_refl 2) product)) (Nat.le_refl 10))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
