/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Bank.Resources
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Util.Real.CapacityCalibration
import all QuantumAlg.Core.Algorithm.AlgorithmRun

/-!
# The actual initializer and terminal pack for a public-capacity zero-round run

The initializer retains its five actual cells, clears the latch, and
prepares the original bank. The empty schedule is identity followed by
the existing paid option pack. The geometry index fixes the layout and
oracle signature independently of the borrowed modulus.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityZero

open Execution

noncomputable section

def geometryIndex (width : Nat) : Nat := 2 ^ width

lemma geometry_width (width : Nat) : modulusBits (geometryIndex width) = width :=
  Nat.clog_pow 2 width (by decide)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat)

/-- Even the real zero-round program retains its prepared bank and five original heads. -/
abbrev post : RuntimeCtx .quantum := Initialized.bank base noQuantum (geometryIndex width)

private def atGeometry (n : Nat) :
    AlgorithmRun (executionModel n) base (Initialized.bank base noQuantum n)
      (.option (.unsignedWord (modulusBits n))) where
  code :=
    (Initialized.ready base noQuantum n).seq
      ((Circuit.id (model := executionModel n) (Initialized.bank base noQuantum n)).seq
        (BitWord.instruction (execution := executionModel n)
          (NativeFactorScan.packOp (Initialized.cells base noQuantum n)
            (Initialized.result base noQuantum n))))
  output := Output.all (Initialized.bank base noQuantum n)
    (.read (.storage (Initialized.result base noQuantum n).toCStorageRef))

/-- The original zero schedule is placed at the actual public width. -/
def run (_positive : 0 < width) :
    AlgorithmRun (CapacityQuery.model width) base (post base noQuantum width)
      (.option (.unsignedWord width)) :=
  let RunAtWidth := fun n => AlgorithmRun (CapacityQuery.model n) base
    (post base noQuantum width) (.option (.unsignedWord n))
  let original : RunAtWidth (modulusBits (geometryIndex width)) :=
    atGeometry base noQuantum (geometryIndex width)
  cast (congrArg RunAtWidth (geometry_width width)) original

private lemma atGeometry_pool_eq (n : Nat) (path : (atGeometry base noQuantum n).code.Path) :
    (atGeometry base noQuantum n).code.resourcePool path =
      Initialized.readyEnvelope n + ResourcePool.singleton (model := executionModel n)
        (.classicalOperation (.nominalEncoding (.packOption (modulusBits n)))) := by
  change ResourcePool.ofList ((Initialized.ready base noQuantum n).eventTrace path.1 ++
    [.classicalOperation (.nominalEncoding (.packOption (modulusBits n)))]) = _
  rw [ResourcePool.ofList_append]
  change (Initialized.ready base noQuantum n).resourcePool path.1 + _ = _
  exact congrArg (fun current => current + _) (Initialized.ready_pool_eq base noQuantum n path.1)

/-- The transported physical zero-round path pays the real latch clear and terminal pack. -/
lemma path_classical_operations (positive : 0 < width)
    (path : (run base noQuantum width positive).code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((run base noQuantum width positive).code.resourcePool path) = 2 := by
  let n := geometryIndex width
  let shapeAt := fun k => AlgorithmRun (CapacityQuery.model k) base
    (post base noQuantum width) (.option (.unsignedWord k))
  let actual : shapeAt (modulusBits n) := atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (actualPath : (cast (congrArg shapeAt same) actual).code.Path) :
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((cast (congrArg shapeAt same) actual).code.resourcePool actualPath) = 2 := by
    subst k
    change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((atGeometry base noQuantum n).code.resourcePool actualPath) = 2
    have accounted := atGeometry_pool_eq base noQuantum n actualPath
    refine (congrArg (fun pool : ResourcePool (executionModel n) =>
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight pool) accounted).trans ?_
    simp [Initialized.readyEnvelope, ResourcePool.weightedCount_add,
      ResourcePool.weightedCount_nsmul,
      ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight]
  exact transfer width (geometry_width width) path

/-- The actual zero-round path never calls the declared modular-exponentiation oracle. -/
lemma path_queries (positive : 0 < width)
    (path : (run base noQuantum width positive).code.Path) :
    ResourcePool.count (model := CapacityQuery.model width)
      (.oracle DeclaredSource.Coordinate.modularExponentiation)
      ((run base noQuantum width positive).code.resourcePool path) = 0 := by
  let n := geometryIndex width
  let shapeAt := fun k => AlgorithmRun (CapacityQuery.model k) base
    (post base noQuantum width) (.option (.unsignedWord k))
  let actual : shapeAt (modulusBits n) := atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (actualPath : (cast (congrArg shapeAt same) actual).code.Path) :
      ResourcePool.count (model := CapacityQuery.model k)
        (.oracle DeclaredSource.Coordinate.modularExponentiation)
        ((cast (congrArg shapeAt same) actual).code.resourcePool actualPath) = 0 := by
    subst k
    change ResourcePool.count (model := executionModel n)
      (.oracle DeclaredSource.Coordinate.modularExponentiation)
      ((atGeometry base noQuantum n).code.resourcePool actualPath) = 0
    have accounted := atGeometry_pool_eq base noQuantum n actualPath
    refine (congrArg (fun pool : ResourcePool (executionModel n) =>
      ResourcePool.count (model := executionModel n)
        (.oracle DeclaredSource.Coordinate.modularExponentiation) pool)
        accounted).trans ?_
    simp [Initialized.readyEnvelope, ResourcePool.count_add, ResourcePool.count_singleton,
      ResourcePool.count_nsmul]
  exact transfer width (geometry_width width) path

/-- The same direct public-capacity calibration selects zero attempts for every large target. -/
lemma count_eq_zero (positive : 0 < width) {target : Real} (large : 1 ≤ target) :
    CapacityCalibration.shorCount width target = 0 :=
  CapacityCalibration.shorCount_zero_of_one_le positive large

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityZero
