/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Tail
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Program
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-!
# Actual runtime phase/carry repair on the original measured-adder ports

The native complements and two original finite-outcome phase passes surround
the real stored-word carry program. Every phase reads the actual original
record cell. The carry reads the low arithmetic positions of the original
full-width source directly. No offset value constructs a circuit, no new
physical helper is allocated and no measured operation is inverted.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The original paid phase instruction reads its real retained outcome cell. -/
def phaseBit (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (index : Fin (width - 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  Instruction.circuit physical sameWires output (.phase (layout.dirty index) index)

/-- Actual finite phase passes visit the same existing dirty bits in source order. -/
def phaseCode (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  Circuit.forRange (width - 2) (phaseBit layout physical sameWires output)

/-- Actual complements surround the two recorded phase passes and the runtime native carry. -/
def code (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  (Circuit.unitary (native physical sameWires layout.complementGates)).seq
    ((phaseCode layout physical sameWires output).seq
      ((Carry.code false false physical sameWires source layout.carryLayout
        (Nat.sub_le width 2)).seq
        ((phaseCode layout physical sameWires output).seq
          (.unitary (native physical sameWires layout.complementGates)))))

/-- Both small structural widths have no phase records and execute a literal empty phase pass. -/
lemma phaseCode_small (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (small : width ≤ 1) :
    phaseCode (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires output =
        Circuit.id (model := .quantum AlgorithmGate.model oracles operations services) ctx := by
  rcases (show width = 0 ∨ width = 1 by omega) with rfl | rfl <;> rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail
