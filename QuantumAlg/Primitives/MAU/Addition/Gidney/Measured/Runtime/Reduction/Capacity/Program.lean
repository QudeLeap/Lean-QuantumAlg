/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Dyadic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Program

/-!
# Actual full-domain modular-row dispatch from the extended modulus

The public capacity determines the physical frame. Width zero needs no row
frame and executes identity. At positive widths, the actual high modulus bit
selects the full-capacity adder or the strict-capacity reduction. The latter
copies the real modulus into a fresh low-word cell before entering the same
proved reduction scope. Neither constructor accepts a mathematical modulus,
offset, branch certificate or arithmetic-action witness.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity

noncomputable section

open Execution ClassicalWorkspace ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- Only positive capacities carry a physical row frame; zero requires no unused wire bank. -/
def Frame (encoding : BinaryLabelEncoding Data) : Nat → Type
  | 0 => Unit
  | width + 1 => Measured.Reduction.Layout encoding (width + 1)

/-- These actual fresh cells record exactly the measured adder's physical outcomes. -/
def dyadicShapes (width : Nat) : List CShape :=
  List.ofFn (fun _ : Fin (width - 2) => CShape.finite 2)

/-- The full-capacity body reads the transported offset and writes the real allocated bank. -/
def dyadicBody (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (dyadicShapes width))
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (same : ctx.quantumWires = inner.quantumWires) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner false :=
  Dyadic.code layout physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct).output

/-- The allocator stores this named body at its actual fresh context. -/
def dyadicContinuation (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (dyadicShapes width))
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (_fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires)
    (_extension : WorkspacePrefix ctx inner) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner :=
  Circuit.embed (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (ContextEmbedding.identity inner)
    (dyadicBody layout physical sameWires offset cells distinct transport same)

/-- Full-capacity execution allocates and releases precisely its real measurement bank. -/
def dyadicProgram (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  withCellsWithQuantumWires (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx (dyadicShapes width) (dyadicContinuation layout physical sameWires offset)

/-- The false arm pays for its real low-word copy before the original measured reduction. -/
def strictContinuation (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    {inner : RuntimeCtx .quantum} (cells : Cells inner [.unsignedWord width])
    (_distinct : cells.Distinct) (transport : Transport ctx inner)
    (_fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires)
    (_extension : WorkspacePrefix ctx inner) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner :=
  (Circuit.embed (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (ContextEmbedding.identity inner)
    (Native.leaf (copyLowOp (transport.liftInput modulus) cells.head.ref))).seq
      (Scope.program layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset))

/-- Strict capacity uses a real fresh modulus word and the accepted scratch/record scope. -/
def strictProgram (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  withCellsWithQuantumWires (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx [.unsignedWord width] (strictContinuation layout wide physical sameWires modulus offset)

/-- Only the public width chooses small structure; the actual modulus bit chooses its real arm. -/
def program (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    {width : Nat} → Frame encoding width → CInputRef ctx (.unsignedWord (width + 1)) →
      CInputRef ctx (.unsignedWord width) →
        Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx
  | 0, _, _, _ => Circuit.id _
  | width + 1, layout, modulus, offset =>
      .ifBit (highInput modulus)
        (dyadicProgram layout physical sameWires offset)
        (if one : width + 1 = 1 then Circuit.id _ else
          strictProgram layout (by omega) physical sameWires modulus offset)

/-- Width zero is actual identity, without requiring an impossible unused physical frame. -/
lemma capacity_program_zero (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding 0) (modulus : CInputRef ctx (.unsignedWord 1))
    (offset : CInputRef ctx (.unsignedWord 0)) :
    program (oracles := oracles) (services := services) physical sameWires layout modulus offset =
      Circuit.id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx := rfl

/-- Positive capacity has the fixed two actual modulus arms before any path is selected. -/
lemma capacity_program_successor (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Measured.Reduction.Layout encoding (width + 1))
    (modulus : CInputRef ctx (.unsignedWord (width + 1 + 1)))
    (offset : CInputRef ctx (.unsignedWord (width + 1))) :
    program (oracles := oracles) (services := services)
      physical sameWires (width := width + 1) layout modulus offset =
      Circuit.ifBit (highInput modulus) (dyadicProgram layout physical sameWires offset)
        (if one : width + 1 = 1 then Circuit.id _ else
          strictProgram layout (by omega) physical sameWires modulus offset) := rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity
