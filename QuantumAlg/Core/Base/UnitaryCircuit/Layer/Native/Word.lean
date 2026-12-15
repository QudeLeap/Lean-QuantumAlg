/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord

/-! # Exact native tokens and ordered physical arguments through actual parallel layers -/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {count : Nat}
  {ambient : QuantumLayout count}

namespace LayerPart

lemma program_nativeWord (part : LayerPart gates oracles ambient) :
    part.program.nativeWord = part.body.nativeWord := rfl

lemma native_nativeWord (application : GateModel.Application gates ambient) :
    (native (oracles := oracles) application).program.nativeWord =
      [(UnitaryLeaf.gate (oracles := oracles) application).nativeInstruction] := rfl

lemma join_nativeWord (first second : LayerPart gates oracles ambient)
    (separate : Disjoint first.placement.selection second.placement.selection) :
    (join first second separate).program.nativeWord =
      first.program.nativeWord ++ second.program.nativeWord := rfl

end LayerPart

/-- The actual parallel construction preserves every full occurrence in traversal order. -/
lemma nativeLayer_nativeWord (applications : List (GateModel.Application gates ambient))
    (separate : applications.Pairwise fun first second =>
      Disjoint first.embedding.selection second.embedding.selection) :
    (nativeLayer (oracles := oracles) applications separate).nativeWord =
      applications.map fun application =>
        (UnitaryLeaf.gate (oracles := oracles) application).nativeInstruction := by
  induction applications with
  | nil => rfl
  | cons first rest ih =>
      change (LayerPart.join (LayerPart.native first) _ _).program.nativeWord = _
      rw [LayerPart.join_nativeWord, LayerPart.native_nativeWord]
      change [_] ++ (nativeLayer rest _).nativeWord = _
      rw [ih]
      rfl

end

end QuantumAlg.UnitaryCircuit
