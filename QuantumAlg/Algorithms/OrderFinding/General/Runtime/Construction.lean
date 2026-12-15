/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Construction

/-!
# One actual width-only source sample and runtime recovery

The existing oracle-relative source sampler runs beside both actual input
words. Its real packed phase output and the original modulus/base references
feed complete runtime recovery after genuine result allocation. Mathematical
input data selects neither the sampler nor a complete recovery member.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

/-- The actual input frame after fresh source-register preparation. -/
abbrev prepared (t width : Nat) : RuntimeCtx .quantum :=
  Sampling.Native.Framed.preparedContext (pre width) (pre_quantumWires width) t width

/-- Both original words coexist with the real source quantum and measured cells. -/
abbrev samplingPost (t width : Nat) : RuntimeCtx .quantum :=
  Sampling.Native.Framed.post (pre width) (pre_quantumWires width) t width

/-- The existing framed sampler is used with its original width-only model and oracle grant. -/
def samplingCode (t width : Nat) :
    Circuit (Sampling.Native.Framed.model t width) (pre width) (samplingPost t width) :=
  Sampling.Native.Framed.code (pre width) (pre_quantumWires width) t width

/-- The actual sampled phase-word run, before continued-fraction recovery. -/
def samplingRun (t width : Nat) :
    AlgorithmRun (Sampling.Native.Framed.model t width)
      (pre width) (samplingPost t width) (.bits t) :=
  Sampling.Native.Framed.run (pre width) (pre_quantumWires width) t width

/-- Lift an original structural read through actual preparation and retained measurements. -/
def samplingInput {shape : CShape} (t width : Nat) (input : CInputRef (pre width) shape) :
    CInputRef (samplingPost t width) shape :=
  MeasurementCells.liftInput 2
    (CInputRef.underRetained
      (input.underOwnedLayout (pre width).canonicalFreshKey (Sampling.Native.runtimeLayout t width)
        (pre width).canonicalFreshKey_fresh
        (Sampling.Native.Framed.preparationDisjoint (pre width) (pre_quantumWires width) t width))
      (prepared t width).canonicalFreshKey (.bits t)
      (prepared t width).canonicalFreshKey_fresh) t

/-- The existing sampler's actual packed measured word. -/
def sampleRef (t width : Nat) : CInputRef (samplingPost t width) (.bits t) :=
  .storage (Sampling.Native.Framed.resultRef (pre width)
    (pre_quantumWires width) t width).toCStorageRef

/-- The final retained result has the original optional widened-order shape. -/
def outputShape (t : Nat) : CShape := .option (.unsignedWord (t + 1))

/-- A genuine fresh result key follows every actual source-sample cell. -/
def resultKey (t width : Nat) : StorageKey := (samplingPost t width).canonicalFreshKey

/-- The final option is allocated separately from the source and both original input words. -/
lemma resultFresh (t width : Nat) : resultKey t width ∉ (samplingPost t width).keys :=
  (samplingPost t width).canonicalFreshKey_fresh

/-- The full manifest retains every input, source system, measurement and final result. -/
@[reducible] def post (t width : Nat) : RuntimeCtx .quantum :=
  (samplingPost t width).addRetained (resultKey t width) (outputShape t) (resultFresh t width)

/-- The actual final result destination. -/
def resultRef (t width : Nat) : CWriteRef (post t width) (outputShape t) :=
  CWriteRef.retainedHead (samplingPost t width) (resultKey t width)
    (outputShape t) (resultFresh t width)

/-- Read the same actual modulus after final result allocation. -/
def modulusInput (t width : Nat) : CInputRef (post t width) (.unsignedWord (width + 1)) :=
  (samplingInput t width (modulusSourceRef width)).underRetained
    (resultKey t width) (outputShape t) (resultFresh t width)

/-- Read the same actual borrowed base after final result allocation. -/
def baseInput (t width : Nat) : CInputRef (post t width) (.canonicalResidue width) :=
  (samplingInput t width (baseSourceRef width)).underRetained
    (resultKey t width) (outputShape t) (resultFresh t width)

/-- Read the sampler's actual packed phase word after final result allocation. -/
def sampleInput (t width : Nat) : CInputRef (post t width) (.bits t) :=
  (sampleRef t width).underRetained (resultKey t width) (outputShape t) (resultFresh t width)

/-- Actual runtime recovery performs every paid modulus copy inside its real power scopes. -/
def recoveryCode (t width : Nat) :
    Circuit (Sampling.Native.Framed.model t width) (post t width) (post t width) :=
  ClassicalRoutines.OrderRecovery.Native.Runtime.into
    (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width)

/-- Retain the real result option and execute the complete runtime recovery program. -/
def recoveryStage (t width : Nat) :
    Circuit (Sampling.Native.Framed.model t width) (samplingPost t width) (post t width) :=
  .seq (.retain (model := Sampling.Native.Framed.model t width)
      (samplingPost t width) (resultKey t width) (outputShape t) (resultFresh t width))
    (recoveryCode t width)

/-- The sole interpreter executes the same actual sample and its dependent recovery. -/
def code (t width : Nat) :
    Circuit (Sampling.Native.Framed.model t width) (pre width) (post t width) :=
  .seq (samplingCode t width) (recoveryStage t width)

/-- Read the final stored option while preserving the complete live output listing. -/
def run (t width : Nat) :
    AlgorithmRun (Sampling.Native.Framed.model t width)
      (pre width) (post t width) (outputShape t) where
  code := code t width
  output := Output.all (post t width) (.read (.storage (resultRef t width).toCStorageRef))

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
