/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Store.Ext

/-! # The original shared cell controls the fixed native correction in any placed context -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx caller : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : {key // key ∈ resultCellKeys output})

private abbrev localGroup :=
  resultCellGroupContext physical sameWires target output key.val

/-- The group operand placed in its caller reads the actual shared cell at the unchanged key. -/
lemma resultCellGroupLocalInput_read
    (placement : ContextEmbedding (localGroup physical sameWires target output key) caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (original : CStorageRef caller (.finite 2)) (keyMatch : original.key = key.val)
    (store : Store caller) :
    (placement.store store).1.read
        (resultCellGroupLocalInput physical sameWires target output key) =
      store.read (.storage original) := by
  let localInput := resultCellGroupLocalInput physical sameWires target output key
  have placed : placement.input localInput = .storage original := by
    change CInputRef.storage _ = .storage original
    apply congrArg CInputRef.storage
    apply CStorageRef.storageRef_eq_of_key
    change placement.keys (output (resultCellRepresentative output key)).key = original.key
    rw [sameKeys]
    exact (resultCellRepresentative_key output key).trans keyMatch.symm
  have read := placement.contextEmbedding_input_read
    (placement.store store).1 (placement.store store).2 localInput
  rw [Prod.mk.eta, Equiv.symm_apply_apply, placed] at read
  exact read.symm

end

end QuantumAlg.EncodedBit.WindowLookup
