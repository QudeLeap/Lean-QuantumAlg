/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Physical
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Backend.Size

/-! # The selected native body counts both enables and each physical placement -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution EncodedBit EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
open Arithmetic.Point.Window
open Arithmetic.Point.Window.Query.Sparse Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

private abbrev queryWidth {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (source : Inputs capacity ctx) := source.highRemaining + source.lowWidth

section

variable {capacity : Nat} (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)

private def columnTime (occurrence : Fin 6) : Nat :=
  let ports := QueryColumns.assignment occurrence
  if occurrence.val = 3 then
    (Native.Exceptional.program params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports)).evaluatedEventDepth Resource.Event.quantumDuration
  else
    (Native.program params (savedEncoding params within ports) (enable params within ports)
      ).evaluatedEventDepth Resource.Event.quantumDuration

end

private lemma serial_word_size_from_duration {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (word : List (GateSpec encoding)) :
    (GateSpec.programList physical oracles word).size =
      2 * (GateSpec.programList physical oracles word).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  rw [GateSpec.gateSpec_programList_size, GateSpec.programList_quantumTime]

private lemma serial_placement_size (placed word duration : Nat)
    (serial : word = 2 * duration + 1) (placement : placed = 1 + word) :
    placed = 2 * duration + 2 := by
  omega

private lemma placed_serial_word_size {Data Target : Type}
    {source : BinaryLabelEncoding Data} {target : BinaryLabelEncoding Target}
    (placement : FullPlacement source target) (oracles : OracleModel)
    (instructions : List (GateSpec source)) :
    let word := GateSpec.programList (QubitLayout.canonical source.width) oracles instructions
    (placement.place word).size = 2 * word.evaluatedEventDepth Resource.Event.quantumDuration + 2 :=
  let word := GateSpec.programList (QubitLayout.canonical source.width) oracles instructions
  serial_placement_size (placement.place word).size word.size
    (word.evaluatedEventDepth Resource.Event.quantumDuration)
    (serial_word_size_from_duration (QubitLayout.canonical source.width) oracles instructions)
    (FullPlacement.place_size placement word)

section

attribute [local irreducible] FullPlacement.place GateSpec.programList
attribute [local irreducible] UnitaryCircuit.size UnitaryCircuit.evaluatedEventDepth

private lemma exceptional_point_body_static_size
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (ports : Arithmetic.Point.PortAssignment) :
    (exceptional params within ports).size =
      2 * (Native.Exceptional.program params (savedEncoding params within ports)
        (enable params within ports) (normal params within ports)
        (enable_normal_ne params within ports)).evaluatedEventDepth Resource.Event.quantumDuration +
          2 := by
  unfold exceptional Native.Exceptional.program
  exact placed_serial_word_size (Arithmetic.Point.Placement.layout within ports) .empty
    (Native.Exceptional.gates params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports))

end

private lemma ordinary_point_body_static_size
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (ports : Arithmetic.Point.PortAssignment) :
    (ordinary params within ports).size =
      2 * (Native.program params (savedEncoding params within ports)
        (enable params within ports)).evaluatedEventDepth Resource.Event.quantumDuration + 2 := by
  let word := Native.program params (savedEncoding params within ports) (enable params within ports)
  calc
    (ordinary params within ports).size = 1 + word.size :=
      FullPlacement.place_size (Arithmetic.Point.Placement.layout within ports) word
    _ = 2 * word.evaluatedEventDepth Resource.Event.quantumDuration + 2 := by
      unfold word Native.program
      rw [serial_word_size_from_duration]
      omega

private lemma point_query_body_static_size
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (occurrence : Fin 6) :
    ((backend params within).pointBody occurrence).size =
      2 * columnTime params within occurrence + 2 := by
  unfold QueryColumns.Backend.pointBody columnTime
  split_ifs
  · exact exceptional_point_body_static_size params within (QueryColumns.assignment occurrence)
  · exact ordinary_point_body_static_size params within (QueryColumns.assignment occurrence)

private lemma placed_point_query_body_static_size {capacity : Nat} (stream : Fin 2)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Arithmetic.Point.Frame.encoding capacity).width).toQuantum) :
    (placePoint (capacity := capacity) stream body).size = 2 + body.size := calc
  _ = 1 + (suffixProgram capacity body).size :=
    FullPlacement.place_size (streamPlacement capacity stream) (suffixProgram capacity body)
  _ = 2 + body.size := by
    rw [Arithmetic.Point.Call.Sparse.Parameters.window_size]
    omega

private lemma three_unitary_syntax_size {gates : GateModel} {oracles : OracleModel}
    {systems : Nat} {layout : QuantumLayout systems}
    (first middle last : UnitaryCircuit gates oracles layout) :
    (first.seq (middle.seq last)).size = 1 + first.size + (1 + middle.size + last.size) := by
  rw [UnitaryCircuit.unitaryCircuit_seq_size, UnitaryCircuit.unitaryCircuit_seq_size]

section

attribute [local irreducible] UnitaryCircuit.size QueryColumns.Backend.body
attribute [local irreducible] QueryColumns.Backend.pointBody columnTime

private lemma backend_query_sequence_size {pointWidth windowWidth : Nat}
    (selected : QueryColumns.Backend pointWidth windowWidth)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :
    (selected.body stream width bounded occurrence).size =
      1 + (selected.enable stream width bounded).size +
        (1 + (selected.place stream (selected.pointBody occurrence)).size +
          (selected.inverseEnable stream width bounded).size) := by
  unfold QueryColumns.Backend.body
  exact three_unitary_syntax_size (selected.enable stream width bounded)
    (selected.place stream (selected.pointBody occurrence))
    (selected.inverseEnable stream width bounded)

private lemma full_query_body_static_size
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :
    (body params within stream width bounded occurrence).size =
      6 + (Enable.program capacity stream width bounded).size +
        2 * columnTime params within occurrence +
        (Enable.inverseProgram capacity stream width bounded).size := by
  unfold body
  exact QueryColumns.Backend.body_size_of_components (backend params within)
    stream width bounded occurrence
    (columnTime params within occurrence)
    (backend_query_sequence_size (backend params within) stream width bounded occurrence)
    (placed_point_query_body_static_size stream ((backend params within).pointBody occurrence))
    (point_query_body_static_size params within occurrence)

end

private lemma native_query_body_static_size
    {ctx : RuntimeCtx .quantum} {capacity : Nat} (source : Inputs capacity ctx)
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
    (occurrence : Fin 6) :
    (source.body params within occurrence).size =
      7 +
        (Enable.program capacity source.stream (queryWidth source) source.bounded).size +
        2 * columnTime params within occurrence +
        (Enable.inverseProgram capacity source.stream (queryWidth source) source.bounded).size := by
  unfold Inputs.body nativeAt
  rw [unitaryOfEqualWires_size, full_query_body_static_size]
  simp only [queryWidth]
  omega

private def scoped_query_body_size
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (data : WindowProgramData params capacity high low ctx bounded) (occurrence : Fin 6) : Nat :=
  (data.source.body params data.physical.within occurrence).size

private lemma scoped_query_static_size_le
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (data : WindowProgramData params capacity high low ctx bounded)
    (wires :
      (QubitLayout.canonical (Arithmetic.Point.Window.encoding capacity).width).toQuantum.wires =
      data.physical.bank.layout.wires)
    (roles : ∀ position, (data.feedback.parity position).role = .workspace)
    (services : ClassicalOracleModel) (occurrence : Fin 6) :
    (data.physicalScopedQuery wires roles services occurrence).size ≤
      capacity + 3 +
        fixedPartSize capacity data.source.lowWidth data.source.highRemaining
          (data.source.parameters occurrence).height +
        scoped_query_body_size data occurrence := by
  unfold WindowProgramData.physicalScopedQuery scoped_query_body_size
  apply Word.selected_size_le

/-- Both enable words and both placements are charged for each of the six occurrences. -/
def querySize (params : Arithmetic.Sparse.Parameters) {w : Nat}
    (within : Arithmetic.Sparse.width params ≤ w) (high low : Nat) (i : Fin 6) : Nat :=
  w + 3 + fixedPartSize w low high (Nat.clog 2 w) + (557 + 2 * columnTime params within i)

variable {params : Arithmetic.Sparse.Parameters} {w high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  (data : WindowProgramData params w high low ctx bounded)

private lemma query_body_bound (i : Fin 6) :
    scoped_query_body_size data i ≤ 557 + 2 * columnTime params data.physical.within i := by
  let source := data.source
  obtain ⟨enable, clear⟩ := enable_program_size_bound w source.stream (queryWidth source)
    source.bounded
  unfold scoped_query_body_size
  rw [native_query_body_static_size]
  exact (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left enable 7) (le_refl _)) clear).trans (by omega)

lemma physical_query_size_le
    (wires : (QubitLayout.canonical (encoding w).width).toQuantum.wires =
      data.physical.bank.layout.wires)
    (roles : ∀ position, (data.feedback.parity position).role = .workspace)
    (services : ClassicalOracleModel) (i : Fin 6) :
    (data.physicalScopedQuery wires roles services i).size ≤
      querySize params data.physical.within high low i :=
  (scoped_query_static_size_le data wires roles services i).trans
    (Nat.add_le_add_left (query_body_bound data i) _)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
