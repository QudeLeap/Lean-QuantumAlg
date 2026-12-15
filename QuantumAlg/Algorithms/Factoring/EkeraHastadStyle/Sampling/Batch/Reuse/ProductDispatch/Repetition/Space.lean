/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Space

/-! # Original live storage of one actual measured member and reset -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

variable {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx)

private abbrev selectedCode (parameter : Parameter N ctx) :=
  Circuit.ProductFieldCases.code (width := modulusBits N) parameter (arm N wires)

private lemma selected_spaces (parameter : Parameter N ctx)
    (path : (selectedCode N wires parameter).Path) :
    (selectedCode N wires parameter).peakResidentSpace path = ctx.residentSpace ∧
      (selectedCode N wires parameter).peakAuxiliarySpace path = ctx.auxiliarySpace := by
  let decoded := Circuit.ProductFieldCases.paths parameter (arm N wires) path
  let raw := ProductDispatch.withFirst N (Circuit.ProductTag.wordIndex decoded.1.first)
  let program := RuntimePlacement.memberProgram (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N) wires N (parameterUnit raw) (parameterTarget raw)
  let child : Circuit RuntimeRound.Fixed.model ctx ctx := .unitary program
  let childPath : child.Path := decoded.2
  have cost := Circuit.ProductFieldCases.path_accounting parameter (arm N wires)
    (fun _ => 0) path
  have resident : child.peakResidentSpace childPath = ctx.residentSpace :=
    Circuit.peakResidentSpace_unitary program childPath
  have auxiliary : child.peakAuxiliarySpace childPath = ctx.auxiliarySpace :=
    Circuit.peakAuxiliarySpace_unitary program childPath
  exact ⟨cost.2.2.2.1.trans resident, cost.2.2.2.2.trans auxiliary⟩

/-- Live storage preserves the original context and simultaneous reset cells. -/
lemma round_spaces (parameter : Parameter N ctx) (cells : Readouts N ctx) (result : Packed N ctx)
    (path : (round N wires parameter cells result).Path) :
    let scratch := RuntimeRound.resetSpace (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (round N wires parameter cells result).peakResidentSpace path ≤ scratch + ctx.residentSpace ∧
      (round N wires parameter cells result).peakAuxiliarySpace path ≤
        scratch + ctx.auxiliarySpace := by
    intro scratch
    let m := shortLogBits N
    let ell := tradeoffBits N
    let width := arithmeticBits N
    let readouts := RuntimeRound.Fixed.readouts m ell width wires cells
    let measure : Circuit RuntimeRound.Fixed.model ctx ctx := Circuit.measurementSequence readouts
    let operation := RuntimeRound.Fixed.packing m ell width cells result
    let packed : Circuit RuntimeRound.Fixed.model ctx ctx := BitWord.instruction operation
    let restart := RuntimeRound.Fixed.resetReload m ell width wires N
    let selected := selectedCode N wires parameter
    let memberPath : selected.Path := path.1
    let measurePath : measure.Path := path.2.1
    let packedPath : packed.Path := path.2.2.1
    let restartPath : restart.Path := path.2.2.2
    have visited (frame : RuntimeCtx .quantum) (present : frame ∈ measure.visitedContexts
        measurePath) : frame = ctx := by
      have sequence := Circuit.measurementSequence_visitedContexts readouts measurePath
      exact (List.mem_replicate.mp (sequence ▸ present)).2
    have member := selected_spaces N wires parameter memberPath
    have measuredResident : measure.peakResidentSpace measurePath ≤ ctx.residentSpace :=
      Circuit.peakResidentSpace_le_of_visited measure measurePath _
        (fun frame present => (congrArg RuntimeCtx.residentSpace (visited frame present)).le)
    have measuredAuxiliary : measure.peakAuxiliarySpace measurePath ≤ ctx.auxiliarySpace :=
      Circuit.peakAuxiliarySpace_le_of_visited measure measurePath _
        (fun frame present => (congrArg RuntimeCtx.auxiliarySpace (visited frame present)).le)
    have packedResident : packed.peakResidentSpace packedPath = ctx.residentSpace :=
      Circuit.peakResidentSpace_classical
        (BitWord.selectedApplication (execution := RuntimeRound.Fixed.model) operation) packedPath
    have packedAuxiliary : packed.peakAuxiliarySpace packedPath = ctx.auxiliarySpace :=
      Circuit.peakAuxiliarySpace_classical
        (BitWord.selectedApplication (execution := RuntimeRound.Fixed.model) operation) packedPath
    have resetResident := RuntimeRound.Fixed.shortDLP_runtimeResetReload_resident m ell width
      wires N restartPath
    have resetAuxiliary := RuntimeRound.Fixed.shortDLP_runtimeResetReload_auxiliary m ell width
      wires N restartPath
    have liveResident : ctx.residentSpace ≤ scratch + ctx.residentSpace :=
      fun _ => Nat.le_add_left _ _
    have liveAuxiliary : ctx.auxiliarySpace ≤ scratch + ctx.auxiliarySpace :=
      fun _ => Nat.le_add_left _ _
    constructor
    · change (selected.seq (measure.seq (packed.seq restart))).peakResidentSpace
        (memberPath, measurePath, packedPath, restartPath) ≤ _
      rw [Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_seq,
        Circuit.peakResidentSpace_seq]
      exact SpacePool.max_le (member.1.le.trans liveResident) <|
        SpacePool.max_le (measuredResident.trans liveResident) <|
          SpacePool.max_le (packedResident.le.trans liveResident) resetResident.le
    · change (selected.seq (measure.seq (packed.seq restart))).peakAuxiliarySpace
        (memberPath, measurePath, packedPath, restartPath) ≤ _
      rw [Circuit.peakAuxiliarySpace_seq, Circuit.peakAuxiliarySpace_seq,
        Circuit.peakAuxiliarySpace_seq]
      exact SpacePool.max_le (member.2.le.trans liveAuxiliary) <|
        SpacePool.max_le (measuredAuxiliary.trans liveAuxiliary) <|
          SpacePool.max_le (packedAuxiliary.le.trans liveAuxiliary) resetAuxiliary.le

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
