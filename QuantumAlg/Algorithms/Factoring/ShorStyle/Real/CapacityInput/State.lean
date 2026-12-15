/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Reference
public import QuantumAlg.Core.Execution.State.Requirement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Execution.SelectionAll.Reference
import all QuantumAlg.Core.Execution.State.Requirement

/-! # The public full-bank and external reference obligation for actual Shor -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput

open Execution Canonical Canonical.DeclaredSource.Runtime

noncomputable section

private abbrev countAt (width : Nat) (target : Real) :=
  CapacityCalibration.shorCount width target

/-- The source result field is the carried option latch after the prescribed chronological heads. -/
def resultInput (width : Nat) (target : Real) :
    CInputRef (finalContext width target) (.option (.unsignedWord width)) :=
  .storage (CapacityLoop.finalFeedback (countAt width target)
    (CapacityMachine.refs (pre width) (noQuantum width) width)).result.toCStorageRef

private lemma runAtCount_readout (width : Nat) (positive : 0 < width) (count : Nat) :
    (CapacityMachine.runAtCount (pre width) (noQuantum width) width positive
      (modulusRef width) count).output.eval =
        fun store => store.read (.storage (CapacityLoop.finalFeedback count
          (CapacityMachine.refs (pre width) (noQuantum width) width)).result.toCStorageRef) := by
  cases count with
  | succ count => rfl
  | zero =>
      let caller := pre width
      let empty := noQuantum width
      let n := CapacityZero.geometryIndex width
      let post := CapacityZero.post caller empty width
      let atWidth := fun k => AlgorithmRun (CapacityQuery.model k) caller post
        (.option (.unsignedWord k))
      let physical : atWidth (modulusBits n) := CapacityZero.atGeometry caller empty n
      have transfer (k : Nat) (same : modulusBits n = k) :
          (cast (congrArg atWidth same) physical).output.eval =
            fun store => store.read (.storage
              (CapacityMachine.refsAt caller empty n k same).result.toCStorageRef) := by
        subst k
        rfl
      exact transfer width (CapacityZero.geometry_width width)

private lemma run_readout (width : Nat) (positive : 0 < width) (target : Real) :
    (run width positive target).output.eval = fun store => store.read (resultInput width target) :=
  runAtCount_readout width positive (countAt width target)

private def desired (width : Nat) (target : Real) {Reference : Register}
    (input : Input (pre width) Reference) :
    DensityOperator ((finalContext width target).register.prod Reference) :=
  bankTarget (finalContext width target) input.state.referenceMarginal

private lemma desired_normalized (width : Nat) (target : Real) {Reference : Register}
    (input : Input (pre width) Reference) : (desired width target input).mass = 1 :=
  bankTarget_normalized (finalContext width target) input

/-- Every actual factor observation requires the complete zero bank jointly with original input. -/
public def stateRequirement (width : Nat) (target : Real) :
    StateRequirement (pre width) (finalContext width target) :=
  .jointReference Finset.univ (.read (resultInput width target))
    (fun Reference input _ => .mixed
      (DensityOperator.observeSelectionWithReference (finalContext width target).quantumLayout
        Finset.univ Reference (desired width target input))
      ((DensityOperator.observeSelectionWithReference_mass
        (finalContext width target).quantumLayout Finset.univ Reference
        (desired width target input)).trans (desired_normalized width target input)))

/-- The same exact run meets the joint requirement for every supported result fiber. -/
lemma stateRequirement_holds (width : Nat) (positive : 0 < width) (target : Real)
    {Reference : Register} (environment : (CapacityQuery.model width).Environment)
    (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState) :
    (stateRequirement width target).Holds original.caller
      ((run width positive target).finalState environment Reference original.state) := by
  classical
  intro value
  apply StatePromise.mixed_fullSelection (finalContext width target).quantumLayout
    Reference (desired width target original.caller)
      (desired_normalized width target original.caller)
  have proven := run_output_mixed positive target environment witness original legal value
  let actual := run width positive target
  let completed := actual.finalState environment Reference original.state
  change (bankPromise (finalContext width target) original.caller).Holds
    ((completed.mapClassical actual.output.eval).block value) at proven
  have read : actual.output.eval = fun store => store.read (resultInput width target) :=
    run_readout width positive target
  rw [read] at proven
  exact proven

end

end QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput
