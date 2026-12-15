/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Size
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Size
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical

/-! # The actual seed, address Hadamard and unseed syntax remain small -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

noncomputable section

private lemma xor_seed_size {D : Type} {enc : BinaryLabelEncoding D}
    {width : Nat} (layout : QubitLayout enc.width) (target : Word enc width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (constant : Fin (2 ^ width)) :
    (wordXProgram layout .empty target distinct constant).size =
      2 * (Word.constantOneIndices constant).length + 2 := by
  rw [wordXProgram, GateSpec.parallelProgramList, UnitaryCircuit.nativeLayer_size,
    List.length_map, Word.xorConstantGates_length]

private lemma resident_seed_static_le (width : Nat) (positive : 0 < width.size)
    (tail : BitVec 3) : (ResidentSeed.program width positive tail).size ≤ 10 := by
  let enc := MAU.Inversion.SharedEEA.encoding width
  let layout : QubitLayout enc.width := QubitLayout.canonical enc.width
  let target : Word enc 4 := ResidentSeed.target width positive
  have separate : Function.Injective (fun index => (target.bit index).wire) :=
    ResidentSeed.target_distinct width positive
  have recorded := @xor_seed_size _ enc 4 layout target separate (ResidentSeed.constant tail)
  calc
    (ResidentSeed.program width positive tail).size =
        2 * (Word.constantOneIndices (ResidentSeed.constant tail)).length + 2 := recorded
    _ ≤ 10 := by
      have count : (Word.constantOneIndices (ResidentSeed.constant tail)).length ≤ 4 :=
        ResidentSeed.seed_count_le tail
      omega

private lemma resident_placed_seed_static_le (width : Nat) (positive : 0 < width.size)
    (tail : BitVec 3) : (ControlledResidentSeed.program width positive tail).size ≤ 14 := by
  let seedWidth := (MAU.Inversion.SharedEEA.encoding width).width
  let poolWidth := (poolEncoding width).width
  let seed : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical seedWidth).toQuantum := ResidentSeed.program width positive tail
  let pooled := UnitaryCircuit.onBinaryPrefix (prefixWidth := seedWidth) poolWidth seed
  let scanWidth := (Scanned.encoding width).width
  let flagsWidth := ExternalWord.flags.width
  let scanned : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical scanWidth).toQuantum := pooled
  let controlled := UnitaryCircuit.onBinaryPrefix (prefixWidth := scanWidth) flagsWidth scanned
  let controlledWidth := (ControlledFrame.encoding width).width
  let controlledBody : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical controlledWidth).toQuantum := controlled
  let savedWidth := (ControlledResidentFrame.savedEncoding width).width
  let grouped := UnitaryCircuit.onBinaryPrefix (prefixWidth := controlledWidth)
    savedWidth controlledBody
  have poolSize : pooled.size = 1 + seed.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size poolWidth seed
  have controlledSize : controlled.size = 1 + pooled.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size flagsWidth scanned
  have groupedSize : grouped.size = 1 + controlled.size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size savedWidth controlledBody
  have placed : (ControlledResidentSeed.program width positive tail).size = 1 + grouped.size :=
    FullPlacement.place_size (ControlledResidentFrame.layout width) grouped
  have inner : seed.size ≤ 10 := resident_seed_static_le width positive tail
  omega

private lemma original_seed_static_le {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) :
    (Seed.program physical).size ≤ 17 := by
  let modulus := Arithmetic.Sparse.modulus params
  let positive := Inversion.Normal.Readout.length_positive modulus physical.nontrivial
  let small := modulus.size
  let residentWidth := (ControlledResidentFrame.encoding small).width
  let body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical residentWidth).toQuantum :=
    ControlledResidentSeed.program small positive (ControlledResidentSeed.tail modulus)
  let frameWidth := (Frame.encoding capacity).width
  let placed : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical frameWidth).toQuantum :=
    Inversion.Normal.Readout.seedProgram modulus capacity physical.inversionWithin
      physical.nontrivial
  have bound : body.size ≤ 14 :=
    resident_placed_seed_static_le small positive (ControlledResidentSeed.tail modulus)
  have placeSize : placed.size = 2 + body.size :=
    Inversion.width_place_size physical.inversionWithin body
  have suffixSize : (Seed.program physical).size = 1 + placed.size :=
    Call.Sparse.Parameters.window_size placed
  omega

private lemma wordH_size {D : Type} {enc : BinaryLabelEncoding D}
    {width : Nat} (physical : QubitLayout enc.width) (target : Word enc width)
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    (wordHadamardProgram physical .empty target distinct).size = 2 * width + 2 := by
  unfold wordHadamardProgram
  rw [UnitaryCircuit.unitaryCircuit_placeAt_size, Gate.HadamardLayer.circuit_size]
  omega

private lemma placed_digitH_static_le {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    (Sequence.digitH same stream width bounded).size ≤ 35 := by
  let enc := encoding capacity
  let layout : QubitLayout enc.width := QubitLayout.canonical enc.width
  let source : Word enc (width + 1) := (Enable.layout capacity stream width bounded).source
  have shared := (Enable.layout capacity stream width bounded).source_injective
  let body : UnitaryCircuit AlgorithmGate.model .empty layout.toQuantum :=
    wordHadamardProgram layout .empty source shared
  have inner : body.size = 2 * (width + 1) + 2 := @wordH_size _ enc (width + 1) layout source shared
  have placed : (Sequence.digitH same stream width bounded).size = 1 + body.size :=
    unitaryOfEqualWires_size layout.toQuantum ctx.quantumLayout same body
  omega

private lemma physical_seed_size {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx) :
    (Seed.native physical).size ≤ 18 := by
  let width := (encoding capacity).width
  let layout : QubitLayout width := QubitLayout.canonical width
  let source : UnitaryCircuit AlgorithmGate.model .empty layout.toQuantum :=
    Seed.program physical
  have original : source.size ≤ 17 := original_seed_static_le physical
  have placed : (Seed.native physical).size = 1 + source.size :=
    unitaryOfEqualWires_size layout.toQuantum ctx.quantumLayout physical.sameWires source
  omega

private lemma seed_rotate_code_size {ctx : RuntimeCtx .quantum} (services : ClassicalOracleModel)
    (seed rotate : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (seedBound : seed.size ≤ 18) (rotateBound : rotate.size ≤ 35) :
    let seedCode : Circuit (Call.Control.model services) ctx ctx false := .unitary seed
    let rotateCode : Circuit (Call.Control.model services) ctx ctx false := .unitary rotate
    (seedCode.seq rotateCode).size ≤ 56 := by
  intro seedCode rotateCode
  have seedSize : seedCode.size = 1 + seed.size := Circuit.circuit_unitary_size seed
  have rotateSize : rotateCode.size = 1 + rotate.size := Circuit.circuit_unitary_size rotate
  have total := Circuit.circuit_seq_size seedCode rotateCode
  omega

variable {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  (data : WindowProgramData params capacity high low ctx bounded)
  {services : ClassicalOracleModel}

private lemma shared_seed_static_le :
    (data.sharedChainSeedCode (services := services)).size ≤ 56 := by
  let source := data.source
  let seed : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
    Seed.native data.physical
  let rotate : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
    Sequence.digitH source.sameWires source.stream
      (source.highRemaining + source.lowWidth) source.bounded
  have seedBound : seed.size ≤ 18 := physical_seed_size data.physical
  have rotateBound : rotate.size ≤ 35 := placed_digitH_static_le source.sameWires source.stream
    (source.highRemaining + source.lowWidth) source.bounded
  unfold WindowProgramData.sharedChainSeedCode Seed.code
  exact seed_rotate_code_size services seed rotate seedBound rotateBound

private lemma shared_unseed_static_le :
    (data.physical.native (services := services) data.unseedPointProgram).size ≤ 37 := by
  let window := (encoding capacity).width
  let source : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical window).toQuantum := Seed.program data.physical
  let reverse : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical window).toQuantum := data.unseedPointProgram
  have original : source.size ≤ 17 := original_seed_static_le data.physical
  have unseed : reverse.size + 1 ≤ 2 * source.size :=
    AlgorithmGate.oracleFreeAdjoints_size_le .empty source
  have placed :
      (data.physical.native (services := services) reverse).size = 2 + reverse.size :=
    Call.Sparse.Parameters.native_size data.physical reverse
  change (data.physical.native (services := services) reverse).size ≤ 37
  omega

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
