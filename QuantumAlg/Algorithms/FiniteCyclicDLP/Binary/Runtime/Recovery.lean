/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Selection
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor

/-! # Checked recovery on the measured prefix selected by the real retry count -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines ClassicalRoutines.FiniteCyclicDLP
open OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}

private def liftInputs {caller inner : RuntimeCtx .quantum} (inputs : Inputs geometry G caller)
    (transport : Transport caller inner) : Inputs geometry G inner where
  order := transport.liftInput inputs.order
  generator := transport.liftInput inputs.generator
  target := transport.liftInput inputs.target

private def liftRetryReads {caller inner : RuntimeCtx .quantum} {width : Nat}
    (reads : RetryReads caller width) (transport : Transport caller inner) :
    RetryReads inner width where
  count := transport.liftInput reads.count
  slot := transport.liftWrite reads.slot
  active := transport.liftWrite reads.active
  slot_distinct := by
    simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using reads.slot_distinct
  active_distinct := by
    simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using
      reads.active_distinct

variable {caller : RuntimeCtx .quantum}

private abbrev sampleShape (geometry : Geometry) : CShape :=
  .fixedVector (geometry.phaseWidth + geometry.phaseWidth) (.finite 2)

private def recoverSampleChecks (inputs : Inputs geometry G caller)
    (sample : CInputRef caller (sampleShape geometry))
    (refs : AttemptRefs caller geometry.phaseWidth) :
    Circuit (geometry.model G) caller caller :=
  (floorIntoCells (model := geometry.model G) inputs.order sample
    refs.inverseSuccess refs.candidate refs.reconstruction).seq
    ((groupCheck inputs.generator inputs.target (.storage refs.candidate.toCStorageRef)
      refs.powerEqualsTarget).seq
      ((BitWord.instruction (execution := geometry.model G) (rawAcceptanceOp refs)).seq
        (BitWord.instruction (execution := geometry.model G) (candidateAcceptanceOp refs))))

/-- Recover the measured residues using the actual order, and use the stored generator and
target in the same original ambient-group check before updating first-accepted. -/
def recoverSample (inputs : Inputs geometry G caller)
    (sample : CInputRef caller (sampleShape geometry))
    (selection : FirstAccepted.Refs caller geometry.phaseWidth) :
    Circuit (geometry.model G) caller caller :=
  withCells (model := geometry.model G) caller (attemptShapes geometry.phaseWidth)
    fun cells _ transport _ =>
      let refs := attemptRefs cells
      let localInputs := liftInputs inputs transport
      let candidate := CInputRef.storage refs.candidate.toCStorageRef
      let accepted := CInputRef.storage refs.acceptedCandidate.toCStorageRef
      (recoverSampleChecks localInputs (transport.liftInput sample) refs).seq
        (FirstAccepted.circuit ⟨accepted, candidate⟩ (liftSelector selection transport))

/-- The same paid count limits recovery to the exact prefix used by the measured rounds. -/
def recover {countWidth : Nat} (inputs : Inputs geometry G caller)
    (reads : RetryReads caller countWidth) (capacity : Nat)
    (samples : Fin capacity → CInputRef caller (sampleShape geometry))
    (output : CWriteRef caller (.option (.unsignedWord geometry.phaseWidth))) :
    Circuit (geometry.model G) caller caller :=
  withCells (model := geometry.model G) caller (selectorShapes geometry.phaseWidth)
    fun cells _ transport _ =>
      let selection := selectorRefs cells
      (selectedSampling (model := geometry.model G) (liftRetryReads reads transport) capacity
        Fin.val (fun index => recoverSample (liftInputs inputs transport)
          (transport.liftInput (samples index)) selection)).seq
        (BitWord.instruction (execution := geometry.model G)
          (selectionPack selection (transport.liftWrite output)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
