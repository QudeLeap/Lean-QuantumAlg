/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Frame
import all QuantumAlg.Core.Execution.Composition.Identity

/-!
# A runtime measured modular row in its actual lexical storage

The same row reads the original transported modulus and offset, uses only its
fresh scratch/measurement cells and releases those exact cells on exit. The
complete original physical quantum wire bank remains live throughout.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope

noncomputable section

open Execution ClassicalWorkspace

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The fixed inner row consumes the allocator's actual fields and actual lifted input refs. -/
def body (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (shapes width))
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (same : ctx.quantumWires = inner.quantumWires) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner false :=
  Reduction.code layout wide physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (transport.liftInput modulus) (transport.liftInput offset)
    (scratch cells) (bank cells distinct).output

/-- The allocator stores this exact identity-embedded body at every actual fresh context. -/
def continuation (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (shapes width))
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (_fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires)
    (_extension : WorkspacePrefix ctx inner) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner :=
  Circuit.embed (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (ContextEmbedding.identity inner)
    (body layout wide physical sameWires modulus offset cells distinct transport same)

/-- Actual lexical entry, the same complete measured row, and the matching reverse-order release.
-/
def program (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  withCellsWithQuantumWires (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx (shapes width) (continuation layout wide physical sameWires modulus offset)

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope
