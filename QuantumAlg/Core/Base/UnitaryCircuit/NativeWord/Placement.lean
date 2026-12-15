/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.NativeWord
public import QuantumAlg.Core.Base.UnitaryCircuit.Placement
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix

/-!
# Exact native words under physical prefix placement

The prefix may have any existing retained suffix. If its original physical
positions are preserved by a subsequent placement, every token, parameter and
ordered physical argument in the complete native word is preserved.
-/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

/-- Preserving each actual prefix wire preserves its exact entire native instruction word. -/
public lemma nativeWord_placeAt_onBinaryPrefix
    {gates : GateModel} {oracles : OracleModel} {prefixWidth suffixWidth count : Nat}
    (target : QuantumLayout count) (position : Fin (prefixWidth + suffixWidth) ↪ Fin count)
    (dimensions : ∀ index,
      ((QuantumSignature.qubits (prefixWidth + suffixWidth)).canonicalPlacement.layout.wire
        index).dimension =
        (target.wire (position index)).dimension)
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits prefixWidth).canonicalPlacement.layout)
    (same : ∀ index : Fin prefixWidth,
      (target.wire (position (Fin.castAdd suffixWidth index))).identity = index.val) :
    (placeAt (QuantumSignature.qubits (prefixWidth + suffixWidth)).canonicalPlacement.layout target
        position dimensions (onBinaryPrefix suffixWidth body)).nativeWord = body.nativeWord := by
  change (body.sequence.relabel
    (addressPermutation
      (QuantumSignature.qubits (prefixWidth + suffixWidth)).canonicalPlacement.layout
      target position).toEmbedding).nativeWord = body.sequence.nativeWord
  apply UnitarySequence.nativeWord_relabel_of_fixed
  intro index
  have actual := addressPermutation_apply
    (QuantumSignature.qubits (prefixWidth + suffixWidth)).canonicalPlacement.layout target position
      (Fin.castAdd suffixWidth index)
  exact actual.trans (same index)

end

end QuantumAlg.UnitaryCircuit
