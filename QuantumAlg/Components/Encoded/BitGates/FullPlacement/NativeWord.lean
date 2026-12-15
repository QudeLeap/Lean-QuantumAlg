/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.NativeWord.Relabel
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord.Relabel
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement

/-! # Complete actual native words under full encoded placement -/

namespace QuantumAlg

namespace EncodedBit.FullPlacement

/-- The actual physical relocation used by the complete supplied circuit placement. -/
noncomputable def nativeAddressMap {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (layout : FullPlacement source target) : Nat ↪ Nat :=
  (UnitaryCircuit.addressPermutation (QubitLayout.canonical source.width).toQuantum
    (QubitLayout.canonical target.width).toQuantum layout.position).toEmbedding

/-- Each original source coordinate is relocated to its actual certified target position. -/
lemma nativeAddressMap_apply {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (layout : FullPlacement source target) (index : Fin source.width) :
    layout.nativeAddressMap index.val = layout.physicalIndex index.val :=
  UnitaryCircuit.addressPermutation_apply (QubitLayout.canonical source.width).toQuantum
    (QubitLayout.canonical target.width).toQuantum layout.position index

/-- Complete actual placement preserves all native operations and maps their ordered addresses. -/
lemma place_nativeWord {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    {gates : GateModel} {oracles : OracleModel} (layout : FullPlacement source target)
    (body : UnitaryCircuit gates oracles (QubitLayout.canonical source.width).toQuantum) :
    (layout.place body).nativeWord = body.nativeWord.map
      (NativeInstruction.relabel layout.nativeAddressMap) := by
  exact UnitarySequence.nativeWord_relabel body.sequence _

end EncodedBit.FullPlacement

end QuantumAlg
