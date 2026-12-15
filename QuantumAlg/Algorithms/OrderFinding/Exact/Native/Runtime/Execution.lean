/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
import all QuantumAlg.Components.Classical.TerminalDecode.Retained
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Execution.Output

/-! # Exact phase readout on the original borrowed modulus and base frame -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime

open Execution
open ShorSourceJoint.SourceRuntimeEndpoint (pre pre_quantumWires)

noncomputable section

/-- The same framed source sampler executes beside the original borrowed inputs. -/
abbrev samplePost (t width : Nat) : RuntimeCtx .quantum :=
  Sampling.Native.Framed.post (pre width) (pre_quantumWires width) t width

/-- The source word is measured using the original modular-exponentiation oracle model. -/
def sampleRun (t width : Nat) :
    AlgorithmRun (Sampling.Native.Framed.model t width)
      (pre width) (samplePost t width) (.bits t) :=
  Sampling.Native.Framed.run (pre width) (pre_quantumWires width) t width

/-- A fresh retained word follows the actual sampling frame. -/
abbrev resultKey (t width : Nat) : StorageKey := (samplePost t width).canonicalFreshKey

lemma resultFresh (t width : Nat) : resultKey t width ∉ (samplePost t width).keys :=
  (samplePost t width).canonicalFreshKey_fresh

/-- The original phase bits and both caller inputs remain live beside the decoded word. -/
abbrev post (t width : Nat) : RuntimeCtx .quantum :=
  (samplePost t width).addRetained (resultKey t width) (.unsignedWord t) (resultFresh t width)

/-- Read the actual phase bits written by the source sample. -/
def sampleRef (t width : Nat) : CInputRef (samplePost t width) (.bits t) :=
  .storage (Sampling.Native.Framed.resultRef
    (pre width) (pre_quantumWires width) t width).toCStorageRef

/-- The real retained decoder uses the packed phase bits as its source. -/
def decoder (t width : Nat) :
    Circuit (Sampling.Native.Framed.model t width) (samplePost t width) (post t width) :=
  ClassicalRoutines.TerminalDecode.routine (model := Sampling.Native.Framed.model t width)
    (samplePost t width) t .bigEndian (sampleRef t width) (resultKey t width) (resultFresh t width)

/-- Sample the dyadic phase and decode the very same stored bits. -/
def run (t width : Nat) :
    AlgorithmRun (Sampling.Native.Framed.model t width)
      (pre width) (post t width) (.unsignedWord t) where
  code := .seq (sampleRun t width).code (decoder t width)
  output := Output.all (post t width) (.read
    (ClassicalRoutines.TerminalDecode.resultRef (samplePost t width) t
      (resultKey t width) (resultFresh t width)))

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime
