/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Carry.Clean
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Bits

/-!
# Fixed native carry words for one actual stored bit

The original carry rows depend on one arithmetic bit each. These two concrete
possibilities retain every original physical port and CNOT conjugation. The
clean-low optimization and native reverse order are handled by the caller.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry

noncomputable section

open EncodedBit GateSpec

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {length : Nat}

/-- The top row before the lower prefix. -/
def descending {length : Nat} (layout : CarryLayout encoding (length + 1))
    (bit : Bool) (positive : 0 < length) : List (GateSpec encoding) :=
  let previous : Fin (length + 1) := ⟨length - 1, by omega⟩
  let current : Fin (length + 1) := Fin.last length
  affineToffoliGates layout.control (layout.source current) (layout.output previous)
    (layout.output current) (layout.control_source_ne current)
    (layout.control_output_ne previous) (layout.source_output_ne current previous)
    (layout.source_output_ne current current)
    (layout.output_ne (by
      intro equal
      have same := congrArg Fin.val equal
      change length - 1 = length at same
      omega))
    bit false

/-- The same top row after the lower prefix. -/
def ascending {length : Nat} (layout : CarryLayout encoding (length + 1))
    (bit : Bool) (positive : 0 < length) : List (GateSpec encoding) :=
  let previous : Fin (length + 1) := ⟨length - 1, by omega⟩
  let current : Fin (length + 1) := Fin.last length
  affineToffoliGates layout.control (layout.source current) (layout.output previous)
    (layout.output current) (layout.control_source_ne current)
    (layout.control_output_ne previous) (layout.source_output_ne current previous)
    (layout.source_output_ne current current)
    (layout.output_ne (by
      intro equal
      have same := congrArg Fin.val equal
      change length - 1 = length at same
      omega))
    bit bit

/-- The original zero-carry low row. -/
def low (layout : CarryLayout encoding length) (bit : Bool) :
    List (GateSpec encoding) :=
  if nonempty : 0 < length then
    let low : Fin length := ⟨0, nonempty⟩
    if bit then
      [.cnot layout.control (layout.source low) (layout.control_source_ne low),
       .toffoli (layout.source low) layout.control (layout.output low)
         (layout.control_source_ne low).symm (layout.source_output_ne low low)
         (layout.control_output_ne low),
       .cnot layout.control (layout.source low) (layout.control_source_ne low)]
    else []
  else []

/-- The original top offset CNOT. -/
def top {length : Nat} (layout : CarryLayout encoding (length + 1))
    (bit : Bool) : List (GateSpec encoding) :=
  if bit then
    [.cnot layout.control (layout.output (Fin.last length))
      (layout.control_output_ne (Fin.last length))]
  else []

/-- The original descending row is literally the corresponding fixed native arm. -/
lemma descending_original (layout : CarryLayout encoding (length + 1))
    (constant : BitVec (length + 1)) (positive : 0 < length) :
    layout.descendingTop constant positive =
      descending layout (constant.getLsbD length) positive := rfl

/-- The original ascending row is literally the corresponding fixed native arm. -/
lemma ascending_original (layout : CarryLayout encoding (length + 1))
    (constant : BitVec (length + 1)) (positive : 0 < length) :
    layout.ascendingTop constant positive =
      ascending layout (constant.getLsbD length) positive := rfl

/-- The low row also depends on its sole arithmetic bit. -/
lemma low_original (layout : CarryLayout encoding length) (constant : BitVec length) :
    layout.lowGates constant = low layout (constant.getLsbD 0) := rfl

/-- The final offset depends on the same top arithmetic bit. -/
lemma top_original (layout : CarryLayout encoding (length + 1))
    (constant : BitVec (length + 1)) :
    layout.topOffsetGates constant = top layout (constant.getLsbD length) := rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry
