/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Stored
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Controlled

/-! # HRS carry under coherent external native control -/

namespace QuantumAlg.MAU.Addition.HRS.Carry.Stored

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

open QuantumAlg.EncodedBit.StoredNative

/-- Width five retains all carry data and true dirty external work in both control sectors. -/
lemma carry_five_dirty (constant : Fin 32) (source : CarryRegisters 5) (active : Bool) :
    GateSpec.stepList (ExternalWord.gates (carryEncoding 5) (carryGates 5 constant))
      (source, (active, true)) =
      (if active then carryOutput 5 constant source else source, (active, true)) := by
  rw [controlled_dirty_true, hrsCarry_step]

end

end QuantumAlg.MAU.Addition.HRS.Carry.Stored
