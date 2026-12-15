/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field

/-! # Field-width numerical ports on the three unchanged complete capacity words -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.WordPort

noncomputable section

/-- Select a field bit on its real original capacity wire. -/
def fieldBit {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (port : WordPort) (index : Fin fieldWidth) : EncodedBit (Frame.encoding capacity) :=
  port.bit capacity (Frame.Field.index within index)

/-- Read the field-width numerical value without removing any physical capacity bit. -/
def fieldValue (fieldWidth : Nat) {capacity : Nat} (port : WordPort)
    (state : Frame.Raw capacity) : Fin (2 ^ fieldWidth) :=
  Frame.Field.lowWord fieldWidth (port.value state)

lemma fieldBit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (port : WordPort) (index : Fin fieldWidth) (state : Frame.Raw capacity) :
    (port.fieldBit within index).get state =
      (port.fieldValue fieldWidth state).val.testBit index.val := by
  rw [fieldBit, bit_get]
  exact (Frame.Field.lowWord_testBit fieldWidth (port.value state) index).symm

lemma fieldBit_wire {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (port : WordPort) (index : Fin fieldWidth) :
    (port.fieldBit within index).wire.val =
      port.physicalIndex capacity (Frame.Field.index within index) :=
  port.bit_wire capacity (Frame.Field.index within index)

lemma fieldValue_full (capacity : Nat) (port : WordPort) (state : Frame.Raw capacity) :
    port.fieldValue capacity state = port.value state :=
  Frame.Field.lowWord_self capacity (port.value state)

lemma fieldBit_full (capacity : Nat) (port : WordPort) (index : Fin capacity) :
    port.fieldBit (Nat.le_refl capacity) index = port.bit capacity index := rfl

lemma fieldBit_index_injective {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (port : WordPort) : Function.Injective (fun index => (port.fieldBit within index).wire) := by
  intro first second same
  exact Frame.Field.index_injective within (port.bit_index_injective capacity same)

lemma fieldBit_ports_disjoint {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (first second : WordPort) (different : first ≠ second) (left right : Fin fieldWidth) :
    (first.fieldBit within left).wire ≠ (second.fieldBit within right).wire :=
  bit_ports_disjoint capacity first second different
    (Frame.Field.index within left) (Frame.Field.index within right)

lemma fieldBit_flag_disjoint {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (port : WordPort) (index : Fin fieldWidth) (flag : Fin 3) :
    (port.fieldBit within index).wire ≠ (arithmeticFlag capacity flag).wire :=
  word_flag_disjoint capacity port (Frame.Field.index within index) flag

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.WordPort
