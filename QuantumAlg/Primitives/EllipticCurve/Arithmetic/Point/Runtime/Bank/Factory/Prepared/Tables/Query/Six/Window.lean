/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Children
import all QuantumAlg.Components.QuditShift.Reset.Circuit
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift

/-! # Retained runtime windows with their actual reset and inverse readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution ClassicalWorkspace EncodedBit
open ClassicalRoutines.EllipticCurve

/-- The retained runtime bank, original table references and actual borrowed modulus. -/
private structure RuntimeWindowBank (ctx : RuntimeCtx .quantum) (w rowCount : Nat) where
  same : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires
  bank : OwnedBank ctx
  sameBank : (Initialization.windowLayout w).toQuantum.wires = bank.layout.wires
  positions : Fin (w + 1) ↪ Fin bank.count
  placement : ∀ index,
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wire
      ((Call.Runtime.word w .numerator).bit index).wire = bank.layout.wire (positions index)
  frame : WindowTables.Outer.Frame ctx w rowCount
  source : CInputRef ctx (.unsignedWord (w + 1))

private def runtimePreparedBank (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = [])
    (input : CInputRef base (Input.shape w capacity)) :
    RuntimeWindowBank (Factory.Prepared.context base w capacity baseCount empty)
      w (2 * (baseCount + 1)) where
  same := Factory.Prepared.complete_wires base w capacity baseCount empty
  bank := Factory.Prepared.Load.windowBank base w capacity baseCount empty
  sameBank := Factory.Prepared.Seed.window_wires base w capacity baseCount empty
  positions := numeratorPositions base w capacity baseCount empty 0
  placement := numeratorPlacement base w capacity baseCount empty 0
  frame := Factory.Prepared.tableFrame base w capacity baseCount empty
  source := Factory.Prepared.Seed.modulusRead base w capacity baseCount empty input

private def RuntimeWindowBank.underPrefix {outer inner : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank outer w rows) (transport : Transport outer inner)
    (same : outer.quantumLayout.wires = inner.quantumLayout.wires)
    (extension : WorkspacePrefix outer inner) : RuntimeWindowBank inner w rows where
  same := bank.same.trans same
  bank := bank.bank.underPrefix extension
  sameBank := bank.sameBank
  positions := bank.positions
  placement := bank.placement
  frame := bank.frame.transport transport
  source := transport.liftInput bank.source

private abbrev runtimeScratchCtx (ctx : RuntimeCtx .quantum) :=
  ctx.addWorkspace ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh

private abbrev runtimeScratchTransport (ctx : RuntimeCtx .quantum) :
    Transport ctx (runtimeScratchCtx ctx) :=
  (Transport.id ctx).underWorkspace ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh

private def runtimeWindowTableBank {ctx inner : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (lift : Transport (runtimeScratchCtx ctx) inner)
    (same : (runtimeScratchCtx ctx).quantumLayout.wires = inner.quantumLayout.wires)
    (extension : WorkspacePrefix (runtimeScratchCtx ctx) inner) :
    RuntimeWindowBank inner w rows :=
  let scratchPrefix := (WorkspacePrefix.refl ctx).underWorkspace ctx.canonicalFreshKey
    .bit ctx.canonicalFreshKey_fresh
  (bank.underPrefix (runtimeScratchTransport ctx) rfl scratchPrefix).underPrefix lift same extension

private def runtimeTableScratch {ctx inner : RuntimeCtx .quantum}
    (lift : Transport (runtimeScratchCtx ctx) inner) : CWriteRef inner .bit :=
  lift.liftWrite (CWriteRef.workspaceHead ctx ctx.canonicalFreshKey .bit
    ctx.canonicalFreshKey_fresh)

private def RuntimeWindowBank.divisionPorts {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (inside : RuntimeWindowBank ctx w rows) (stream : Fin 2) (high low : Nat)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
    (table : WindowTables.TableFrame ctx w (2 ^ (high + low + 1))) : DivisionPorts ctx w where
  stream := stream
  highRemaining := high
  lowWidth := low
  bounded := bounded
  fits := fits
  sameWires := inside.same
  table := table
  bank := inside.bank
  positions := inside.positions
  placement := inside.placement
  source := inside.source

private def RuntimeWindowBank.feedbackCode {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (stream : Fin 2) (high low : Nat) (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
    (table : WindowTables.TableFrame ctx w (2 ^ (high + low + 1)))
    (scratch : CWriteRef ctx .bit) : Circuit (StoredWordInput.model services) ctx ctx true :=
  runtimeSixQueryFeedback (ctx := ctx) (w := w) services
    (bank.divisionPorts stream high low bounded fits table) bank.bank bank.sameBank scratch

private def runtimeWindowTableBody {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (stream : Fin 2) (high low : Nat) (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
    {inner : RuntimeCtx .quantum}
    (lift : Transport (runtimeScratchCtx ctx) inner)
    (same : (runtimeScratchCtx ctx).quantumLayout.wires = inner.quantumLayout.wires)
    (extension : WorkspacePrefix (runtimeScratchCtx ctx) inner)
    (table : WindowTables.TableFrame inner w (2 ^ (high + low + 1))) :
    Circuit (StoredWordInput.model services) inner inner true :=
  let inside := runtimeWindowTableBank bank lift same extension
  let scratch : CWriteRef inner .bit := runtimeTableScratch (ctx := ctx) (inner := inner) lift
  RuntimeWindowBank.feedbackCode (ctx := inner) (w := w) (rows := rows)
    inside services stream high low bounded fits table scratch

/-- Build and remove the same five paid tables around the actual six-query bank body. -/
private def runtimeWindowBankCode {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (row : Fin rows) (stream : Fin 2) (high low : Nat)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  let lift := runtimeScratchTransport ctx
  Circuit.workspace (model := StoredWordInput.model services) ctx
    ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh
    ((bank.frame.transport lift).withConstructedRuntimeQuantumTables row
      (runtimeWindowTableBody bank services stream high low bounded fits))

private abbrev FourierPorts := QuantumFourierTransform.Semiclassical.Window.Ports

private def runtimeDigitPositions {ctx : RuntimeCtx .quantum} {w width : Nat}
    (same : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (bounded : width ≤ 15) : Fin (width + 1) ↪ Fin ctx.systemCount :=
  ⟨fun bit => positionsOfEqualWires _ _ same ((digitWord w stream width bounded).bit bit).wire,
    fun _ _ eq => digitWord_distinct w stream width bounded
      ((positionsOfEqualWires _ _ same).injective eq)⟩

private lemma runtimeDigitPositions_qubit {ctx : RuntimeCtx .quantum} {w width : Nat}
    (same : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) (stream : Fin 2) (bounded : width ≤ 15)
    (bit : Fin (width + 1)) :
    (ctx.quantumLayout.wire (runtimeDigitPositions same stream bounded bit)).dimension = 2 :=
  congrArg QuantumWire.dimension
    ((wireAtCorrespondingPosition _ _ same ((digitWord w stream width bounded).bit bit).wire).trans
      (QubitLayout.toQuantum_wire _ _))

private abbrev FourierPosition := QuantumFourierTransform.Semiclassical.Window.BitPosition

private def runtimeReadoutPorts {ctx : RuntimeCtx .quantum} {w rows total width : Nat}
    (bank : RuntimeWindowBank ctx w rows) (stream : Fin 2)
    (start : Nat) (bounded : width ≤ 15) (within : start + (width + 1) ≤ total)
    (results : FourierPosition total → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective fun position => (results position).key) :
    FourierPorts ctx total (width + 1) where
  stream := stream
  start := start
  within := within
  wires := runtimeDigitPositions bank.same stream bounded
  qubits := runtimeDigitPositions_qubit bank.same stream bounded
  results := results
  results_injective := distinct

private def runtimeResetCode {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : FourierPorts ctx total active)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) ctx ctx := by
  exact (.embed (ContextEmbedding.identity ctx)
    (Circuit.forRange active fun bit =>
      QuditShift.resetCircuit (ports.wires bit)
        (QubitReadouts.outputAt _ (ports.qubits bit) output)
        (QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
        BitWord.model services false))

/-- Reset the original active wires, execute the paid point window, then read the same wires. -/
private def runtimeWindowCode {ctx : RuntimeCtx .quantum} {w rows total high low : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (row : Fin rows) (stream : Fin 2) (start : Nat)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w) (within : start + (high + low + 1) ≤ total)
    (results : FourierPosition total → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective fun position => (results position).key)
    (reset : CWriteRef ctx (.finite 2)) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  let ports := runtimeReadoutPorts bank stream start bounded within results distinct
  let resetCode := runtimeResetCode ports reset services
  resetCode.seq ((runtimeWindowBankCode bank services row stream high low bounded fits).seq
    (QuantumFourierTransform.Semiclassical.Window.liftedInverse ports))

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
