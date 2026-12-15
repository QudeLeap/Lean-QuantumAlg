/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Division.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Square.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Reflection.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Multiplication.Normal.Program
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope

/-! # Runtime six-query operations under the original feedback allocator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query
noncomputable section
open Execution ClassicalWorkspace EncodedBit

/-- Original measured query syntax at its allocation-free instruction index. -/
private def runtimeSixQueryAt {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (query : RuntimeQuery.DivisionParameters w inner)
    (occurrence : Fin 6) : Circuit (StoredWordInput.model services) inner inner true :=
  Circuit.embed (ContextEmbedding.identity inner)
    (RuntimeQuery.circuit w (ctx := inner) (services := services) query.stream
      query.highRemaining query.lowWidth query.bounded query.fits
      query.sameWires query.frame.arrays
      (query.feedback.queryOutput (Nat.le_succ w)) query.feedback.queryMask
      query.feedback.parity query.feedback.temporary occurrence)

/-- The actual embedded query at each of the six occurrences includes every output fiber. -/
private def runtimeSixQueryAtInstrument {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (query : RuntimeQuery.DivisionParameters w inner)
    (occurrence : Fin 6) (environment : (StoredWordInput.model services).Environment) :
    Instrument (runtimeSixQueryAt services query occurrence)
      (query.Outcome services) environment :=
  query.embeddedQueryInstrument occurrence environment

/-- Literal inverse enable, using the same physical window placement. -/
private def runtimeSixClearEnable {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (query : RuntimeQuery.DivisionParameters w inner)
    (physical : Call.Runtime.Parameters w inner) :
    Circuit (StoredWordInput.model services) inner inner true :=
  Circuit.unitary
    (Call.Control.placed (ctx := inner) (Nat.succ w)
      (Call.Runtime.windowPlacement (ctx := inner) w physical.sameWires)
      (Window.Enable.inverseProgram (Nat.succ w) query.stream query.width query.bounded))

/-- Literal full-window inverse normal test. -/
private def runtimeSixClearNormal {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (physical : Call.Runtime.Parameters w inner) :
    Circuit (StoredWordInput.model services) inner inner true :=
  Circuit.unitary
    (unitaryOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
      inner.quantumLayout physical.sameWires
      (UnitaryCircuit.onCanonicalBinarySuffix (RuntimeWorkspace.encoding w).width
        (Chain.Normal.inverseProgram (w + 1))))

/-- Original forward enable instruction at the same physical window placement. -/
private def runtimeSixEnable {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (query : RuntimeQuery.DivisionParameters w inner)
    (physical : Call.Runtime.Parameters w inner) :
    Circuit (StoredWordInput.model services) inner inner true :=
  Call.Control.native (ctx := inner) (w + 1) physical.frame.window
    (Window.Enable.program (w + 1) query.stream query.width query.bounded)

private def runtimeSixReflection {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (physical : Call.Runtime.Parameters w inner) :
    Circuit (StoredWordInput.model services) inner inner true :=
  @Circuit.unitary AlgorithmGate.model .empty inner BitWord.model services true
    (RuntimeReflection.Window.native (ctx := inner) w physical.sameWires)

/-- Select the six actual queries before constructing the complete retained chain. -/
private def runtimeSixChildrenWith {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (query : RuntimeQuery.DivisionParameters w inner)
    (physical : Call.Runtime.Parameters w inner) (originalWindow : OwnedBank inner)
    (sameWindow : (Initialization.windowLayout w).toQuantum.wires =
      originalWindow.layout.wires)
    (modulusScratch : CWriteRef inner .bit)
    (queries : Fin 6 → Circuit (StoredWordInput.model services) inner inner true) :
    Chain.Program.Children (StoredWordInput.model services) inner true :=
  let residentSeed : Circuit (StoredWordInput.model services) inner inner true :=
    RuntimeSeed.code (services := services) w originalWindow
      (Initialization.windowLayout w) sameWindow physical.source
  let modulusLoad : Circuit (StoredWordInput.model services) inner inner true :=
    StoredWordInput.code (QubitLayout.canonical (prefixEncoding w).width)
      physical.sameWires (modulusWord w) physical.source modulusScratch
  let children : Chain.Program.Children
      (StoredWordInput.model services) inner true := {
    seed := residentSeed.seq
      (modulusLoad.seq (digitCode w physical.sameWires services query.stream
        (query.highRemaining + query.lowWidth) query.bounded))
    unseed := residentSeed.seq modulusLoad
    query := queries
    enable := runtimeSixEnable services query physical
    clearEnable := runtimeSixClearEnable services query physical
    division := Call.code (Data := RuntimeBank.Prefix w)
      (encoding := RuntimeBank.prefixEncoding w)
      (capacity := Nat.succ w) (ctx := inner) (services := services)
      (allowAllocation := true)
      physical.frame (physical.backend (services := services))
      query.stream query.width query.bounded
      .division
    multiplication := Call.code (Data := RuntimeBank.Prefix w)
      (encoding := RuntimeBank.prefixEncoding w)
      (capacity := Nat.succ w) (ctx := inner) (services := services)
      (allowAllocation := true)
      physical.frame (physical.backend (services := services))
      query.stream query.width query.bounded
      .multiplication
    subtractSquare := Runtime.Square.code (ctx := inner) w physical.sameWires
      (services := services) (allowAllocation := true)
    normal := Call.Runtime.Multiplication.Normal.code (ctx := inner) w physical.sameWires true
      (services := services)
    clearNormal := runtimeSixClearNormal services physical
    reflect := runtimeSixReflection services physical
  }
  children

/-- Literal six-query children on the original complete allocated bank. -/
private def runtimeSixQueryChildren {w : Nat} {inner : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (query : RuntimeQuery.DivisionParameters w inner)
    (physical : Call.Runtime.Parameters w inner) (originalWindow : OwnedBank inner)
    (sameWindow : (Initialization.windowLayout w).toQuantum.wires =
      originalWindow.layout.wires)
    (modulusScratch : CWriteRef inner .bit) :
    Chain.Program.Children (StoredWordInput.model services) inner true :=
  runtimeSixChildrenWith services query physical originalWindow sameWindow modulusScratch
    (runtimeSixQueryAt services query)

/-- The actual allocation supplies the same feedback, bank and lifted scratch port. -/
private def runtimeSixQueryAllocated {ctx inner : RuntimeCtx .quantum} {w : Nat}
    (services : ClassicalOracleModel) (ports : DivisionPorts ctx w)
    (originalWindow : OwnedBank ctx)
    (sameWindow : (Initialization.windowLayout w).toQuantum.wires = originalWindow.layout.wires)
    (modulusScratch : CWriteRef ctx .bit)
    (allocation : QuantumAllocationFrame ctx ctx inner
      (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))) :
    Circuit (StoredWordInput.model services) inner inner true :=
  let query := divisionCellsQueryData ports allocation
  let physical := query.divisionParameters (divisionCellsPhysicalData ports allocation)
  (runtimeSixQueryChildren services query physical
    (originalWindow.underPrefix allocation.extension) sameWindow
    (allocation.transport.liftWrite modulusScratch)).circuit

/-- Original feedback allocation, with every cell and structural prefix retained. -/
private def runtimeSixQueryFeedback {ctx : RuntimeCtx .quantum} {w : Nat}
    (services : ClassicalOracleModel) (ports : DivisionPorts ctx w)
    (originalWindow : OwnedBank ctx)
    (sameWindow : (Initialization.windowLayout w).toQuantum.wires = originalWindow.layout.wires)
    (modulusScratch : CWriteRef ctx .bit) :
    Circuit (StoredWordInput.model services) ctx ctx true :=
  withCellsWithQuantumWires (model := StoredWordInput.model services) ctx
    (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))
    fun {_inner} cells distinct lift separated same extension =>
      runtimeSixQueryAllocated services ports originalWindow sameWindow modulusScratch
        (QuantumAllocationFrame.mk cells distinct lift separated same extension)

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
