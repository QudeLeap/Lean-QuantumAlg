/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Bank.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Peak
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Scan.Storage

/-! # Complete live-space bounds of the same warm or zero-round capacity code -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (width : Nat)

private lemma ready_resident (path : (ready base noQuantum width).Path) :
    (ready base noQuantum width).peakResidentSpace path ≤
      (bank base noQuantum width).residentSpace := by
  let n := CapacityZero.geometryIndex width
  have transfer (k : Nat) (same : modulusBits n = k)
      (selected : (readyAt base noQuantum n k same).Path) :
      (readyAt base noQuantum n k same).peakResidentSpace selected ≤
        (Initialized.bank base noQuantum n).residentSpace := by
    subst k
    exact Initialized.ready_resident_le base noQuantum n selected
  exact transfer width (CapacityZero.geometry_width width) path

private lemma zero_resident (positive : 0 < width)
    (path : (CapacityZero.run base noQuantum width positive).code.Path) :
    (CapacityZero.run base noQuantum width positive).code.peakResidentSpace path ≤
      (bank base noQuantum width).residentSpace := by
  let n := CapacityZero.geometryIndex width
  let atWidth := fun k => AlgorithmRun (CapacityQuery.model k) base
    (CapacityZero.post base noQuantum width) (.option (.unsignedWord k))
  let physical : atWidth (modulusBits n) := CapacityZero.atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (selected : (cast (congrArg atWidth same) physical).code.Path) :
      (cast (congrArg atWidth same) physical).code.peakResidentSpace selected ≤
        (Initialized.bank base noQuantum n).residentSpace := by
    subst k
    let initial := Initialized.ready base noQuantum n
    let empty := Circuit.id (allowAllocation := true) (model := executionModel n)
      (Initialized.bank base noQuantum n)
    let output := NativeFactorScan.packOp (Initialized.cells base noQuantum n)
      (Initialized.result base noQuantum n)
    let tail := BitWord.instruction (execution := executionModel n) output
    have identity := Circuit.peakResidentSpace_id (model := executionModel n) selected.2.1
    have packed := Circuit.peakResidentSpace_classical
      (BitWord.selectedApplication (execution := executionModel n) output) selected.2.2
    have closed := (Circuit.peakResidentSpace_seq empty tail selected.2).le.trans
      (SpacePool.max_le identity.le packed.le)
    exact (Circuit.peakResidentSpace_seq initial (empty.seq tail) selected).le.trans
      (SpacePool.max_le (Initialized.ready_resident_le base noQuantum n selected.1) closed)
  exact transfer width (CapacityZero.geometry_width width) path

/-- The actual initial, round and final peaks lie under the last live frame and one scratch. -/
lemma runAtCount_resident_le (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.peakResidentSpace path ≤
      (post base noQuantum width count).residentSpace + CapacityRound.scratchSpace width := by
  cases count with
  | zero =>
      exact (zero_resident base noQuantum width positive path).trans
        (fun axis => Nat.le_add_right _ _)
  | succ count =>
      let initial := ready base noQuantum width
      let round := CapacityLoop.code (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1)
      have rootBound : initial.peakResidentSpace path.1 ≤
          (post base noQuantum width (count + 1)).residentSpace +
            CapacityRound.scratchSpace width :=
        (ready_resident base noQuantum width path.1).trans
          ((CapacityLoop.context_resident_mono (bank base noQuantum width) width (count + 1)).trans
            (fun axis => Nat.le_add_right _ _))
      have laterBound := CapacityLoop.code_resident_le (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1) path.2
      exact (Circuit.peakResidentSpace_seq initial round path).le.trans
        (SpacePool.max_le rootBound laterBound)

private lemma ready_auxiliary (path : (ready base noQuantum width).Path) :
    (ready base noQuantum width).peakAuxiliarySpace path ≤
      (bank base noQuantum width).auxiliarySpace := by
  let n := CapacityZero.geometryIndex width
  have transfer (k : Nat) (same : modulusBits n = k)
      (selected : (readyAt base noQuantum n k same).Path) :
      (readyAt base noQuantum n k same).peakAuxiliarySpace selected ≤
        (Initialized.bank base noQuantum n).auxiliarySpace := by
    subst k
    exact Initialized.ready_auxiliary_le base noQuantum n selected
  exact transfer width (CapacityZero.geometry_width width) path

private lemma zero_auxiliary (positive : 0 < width)
    (path : (CapacityZero.run base noQuantum width positive).code.Path) :
    (CapacityZero.run base noQuantum width positive).code.peakAuxiliarySpace path ≤
      (bank base noQuantum width).auxiliarySpace := by
  let n := CapacityZero.geometryIndex width
  let atWidth := fun k => AlgorithmRun (CapacityQuery.model k) base
    (CapacityZero.post base noQuantum width) (.option (.unsignedWord k))
  let physical : atWidth (modulusBits n) := CapacityZero.atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (selected : (cast (congrArg atWidth same) physical).code.Path) :
      (cast (congrArg atWidth same) physical).code.peakAuxiliarySpace selected ≤
        (Initialized.bank base noQuantum n).auxiliarySpace := by
    subst k
    let initial := Initialized.ready base noQuantum n
    let empty := Circuit.id (allowAllocation := true) (model := executionModel n)
      (Initialized.bank base noQuantum n)
    let output := NativeFactorScan.packOp (Initialized.cells base noQuantum n)
      (Initialized.result base noQuantum n)
    let tail := BitWord.instruction (execution := executionModel n) output
    have identity := Circuit.peakAuxiliarySpace_id (model := executionModel n) selected.2.1
    have packed := Circuit.peakAuxiliarySpace_classical
      (BitWord.selectedApplication (execution := executionModel n) output) selected.2.2
    have closed := (Circuit.peakAuxiliarySpace_seq empty tail selected.2).le.trans
      (SpacePool.max_le identity.le packed.le)
    exact (Circuit.peakAuxiliarySpace_seq initial (empty.seq tail) selected).le.trans
      (SpacePool.max_le (Initialized.ready_auxiliary_le base noQuantum n selected.1) closed)
  exact transfer width (CapacityZero.geometry_width width) path

/-- The actual initial, round and final peaks lie under the last live frame and one scratch. -/
lemma runAtCount_auxiliary_le (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.peakAuxiliarySpace path ≤
      (post base noQuantum width count).auxiliarySpace + CapacityRound.scratchSpace width := by
  cases count with
  | zero =>
      exact (zero_auxiliary base noQuantum width positive path).trans
        (fun axis => Nat.le_add_right _ _)
  | succ count =>
      let initial := ready base noQuantum width
      let round := CapacityLoop.code (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1)
      have rootBound : initial.peakAuxiliarySpace path.1 ≤
          (post base noQuantum width (count + 1)).auxiliarySpace +
            CapacityRound.scratchSpace width :=
        (ready_auxiliary base noQuantum width path.1).trans
          ((CapacityLoop.context_auxiliary_mono (bank base noQuantum width) width (count + 1)).trans
            (fun axis => Nat.le_add_right _ _))
      have laterBound := CapacityLoop.code_auxiliary_le (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1) path.2
      exact (Circuit.peakAuxiliarySpace_seq initial round path).le.trans
        (SpacePool.max_le rootBound laterBound)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
