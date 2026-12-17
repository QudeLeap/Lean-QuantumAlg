/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size.Bounds

/-! # Stored circuit size of selected exposure -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines ClassicalAlgorithms.Modular
open FiniteCyclicDLP.RawRecovery.Native

noncomputable section

private lemma norm_exposure_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (input : CInputRef ctx (FiniteCyclicDLP.InputShape width))
    (order : CInputRef ctx (.unsignedWord (width + 1))) (success : CInputRef ctx .bit)
    (status : CWriteRef ctx .bit) (output : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (withSelectedExposure (model := model) input order success status output reconstruction).size =
      31 := by
  simp only [withSelectedExposure, exposureBody, exposureCopyBody,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.withRecovery,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.recoveryPlaced,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.recoveryBody,
    ClassicalRoutines.Modular.NativePower.Runtime.scopedMultiply_size,
    Circuit.circuit_workspace_size, Circuit.circuit_ifBit_size, Circuit.circuit_seq_size,
    Circuit.circuit_id_size, BitWord.instruction, Circuit.circuit_classical_size]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
