/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Construction
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan.Iteration

/-!
# Complete recovery from the actual runtime modulus and sample

Only word widths and structural caller references determine this circuit.
The genuine recovery fields enclose the original phase decoder and cursor
initialization, the runtime-modulus finite scan, and the original final pack.
Every allocated field has its matching release.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth phaseBits : Nat}

/-- Complete actual initialization, finite scan and final stored-result encoding. -/
noncomputable def recoveryBody
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits))
    (output : CWriteRef ctx (outputShape phaseBits)) :
    Circuit model (recoveryContext ctx modulusWidth (phaseBits + 1))
      (recoveryContext ctx modulusWidth (phaseBits + 1)) :=
  .seq (initializeScan (model := model) ctx modulusWidth phaseBits sample)
    (.seq (scan (model := model)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
      (recoveryCells ctx modulusWidth (phaseBits + 1))
      (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits))
      (BitWord.instruction (execution := model) (packRecoveredOp output)))

/-- Native recovery from the original stored base and phase bits into an existing option cell. -/
noncomputable def into (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits))
    (output : CWriteRef ctx (outputShape phaseBits)) : Circuit model ctx ctx :=
  scopeRecoveryFields (model := model) ctx modulusWidth (phaseBits + 1) recoveryFields
    (recoveryBody (model := model) modulus base sample output)

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
