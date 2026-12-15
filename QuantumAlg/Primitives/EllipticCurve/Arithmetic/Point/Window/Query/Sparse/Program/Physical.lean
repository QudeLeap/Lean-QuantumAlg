/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Stream
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Backend
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Parameters.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Construction.Parameters

/-! # Original sparse query arithmetic and physical parameters -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open EncodedBit Execution

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

abbrev Saved (ports : PortAssignment) := Point.Native.SparseClean.Saved params within ports

def savedEncoding (ports : PortAssignment) :=
  Point.Native.SparseClean.savedEncoding params within ports

def enable (ports : PortAssignment) : EncodedBit (savedEncoding params within ports) :=
  Point.Native.SparseClean.outerBit params within ports
    (Placement.retainedPort within ports
      (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within))
      (Call.Phase.Enable.outside within ports (Call.Phase.Enable.capacity_pos params within)))

def normal (ports : PortAssignment) : EncodedBit (savedEncoding params within ports) :=
  Point.Native.SparseClean.outerBit params within ports (Placement.savedNormal within ports)

lemma enable_normal_ne (ports : PortAssignment) :
    (enable params within ports).wire ≠ (normal params within ports).wire := by
  intro same
  have positions := congrArg Fin.val same
  have inner :
      (Placement.retainedPort within ports
        (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within))
        (Call.Phase.Enable.outside within ports
          (Call.Phase.Enable.capacity_pos params within))).wire =
      (Placement.savedNormal within ports).wire := by
    apply Fin.ext
    change Arithmetic.Sparse.width params + _ = Arithmetic.Sparse.width params + _ at positions
    omega
  apply Placement.retainedPort_ne within ports
    (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within))
    (Frame.normalBit capacity)
    (Call.Phase.Enable.outside within ports (Call.Phase.Enable.capacity_pos params within))
    (Placement.suffix_outside within ports (Frame.normalBit capacity)
      (by rw [Frame.normalBit_wire]; omega)) ?_ inner
  intro collision
  have values := congrArg Fin.val collision
  rw [Call.Phase.Enable.flag_wire, Frame.normalBit_wire] at values
  have scan := MAU.Inversion.SharedEEA.Scanned.encoding_width capacity
  have original := MAU.Inversion.SharedEEA.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth at scan
  omega

def ordinary (ports : PortAssignment) :=
  (Placement.layout within ports).place
    (Native.program params (savedEncoding params within ports) (enable params within ports))

def exceptional (ports : PortAssignment) :=
  (Placement.layout within ports).place
    (Native.Exceptional.program params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports))

def ordinaryStep (ports : PortAssignment) :=
  (Placement.layout within ports).step
    (GateSpec.stepList (Native.gates params (savedEncoding params within ports)
      (enable params within ports)))

def exceptionalStep (ports : PortAssignment) :=
  (Placement.layout within ports).step
    (GateSpec.stepList (Native.Exceptional.gates params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports)))

lemma ordinary_realizes (ports : PortAssignment) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (ordinary params within ports)
      environment (ordinaryStep params within ports) :=
  (Placement.layout within ports).place_realizes
    (Native.program_realizes params (savedEncoding params within ports)
      (enable params within ports) environment)

lemma exceptional_realizes (ports : PortAssignment)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (exceptional params within ports)
      environment (exceptionalStep params within ports) :=
  (Placement.layout within ports).place_realizes
    (Native.Exceptional.program_realizes params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports) environment)

def placePoint (stream : Fin 2)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :=
  (streamPlacement capacity stream).place (suffixProgram capacity body)

def backend : QueryColumns.Backend (Frame.encoding capacity).width (encoding capacity).width where
  ordinary := ordinary params within
  exceptional := exceptional params within
  place := placePoint
  enable := fun stream width bounded => Enable.program capacity stream width bounded
  inverseEnable := fun stream width bounded => Enable.inverseProgram capacity stream width bounded

def body (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :=
  (backend params within).body stream width bounded occurrence

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open EncodedBit Execution

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

def selectedStep (occurrence : Fin 6) :=
  if occurrence.val = 3 then exceptionalStep params within (QueryColumns.assignment occurrence)
  else ordinaryStep params within (QueryColumns.assignment occurrence)

lemma selected_realizes (occurrence : Fin 6) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity)
      ((backend params within).pointBody occurrence) environment
      (selectedStep params within occurrence) := by
  unfold QueryColumns.Backend.pointBody selectedStep
  split_ifs
  · exact exceptional_realizes params within (QueryColumns.assignment occurrence) environment
  · exact ordinary_realizes params within (QueryColumns.assignment occurrence) environment

def placedStep (stream : Fin 2) (occurrence : Fin 6) : Raw capacity → Raw capacity :=
  (streamPlacement capacity stream).step
    (fun state => (selectedStep params within occurrence state.1, state.2))

lemma placed_realizes (stream : Fin 2) (occurrence : Fin 6)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding capacity)
      ((backend params within).place stream ((backend params within).pointBody occurrence))
      environment (placedStep params within stream occurrence) :=
  (streamPlacement capacity stream).place_realizes
    ((selected_realizes params within occurrence environment).onBinaryPrefix
      (right := BinaryLabelEncoding.prod addressEncoding (extraEncoding capacity)))

def bodyStep (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (state : Raw capacity) : Raw capacity :=
  Enable.step capacity stream width bounded
    (placedStep params within stream occurrence (Enable.step capacity stream width bounded state))

lemma body_realizes (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding capacity) (body params within stream width bounded occurrence)
      environment (bodyStep params within stream width bounded occurrence) :=
  (Enable.program_realizes capacity stream width bounded environment).seq
    ((placed_realizes params within stream occurrence environment).seq
      (Enable.inverseProgram_realizes capacity stream width bounded environment))

variable {ctx : RuntimeCtx .quantum}
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)

def nativeAt (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :=
  unitaryOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
    (body params within stream width bounded occurrence)

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open Execution EncodedBit.WindowLookup

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) {ctx : RuntimeCtx .quantum}
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity)
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (output : Fin capacity → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits capacity))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)

def queryParameters (occurrence : Fin 6) :=
  QueryConstruction.parameters
    (queryPlacement (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits
      sameWires output mask parity temporary) arrays occurrence

/-- Every query reads the selected column through its actual original Store reference. -/
lemma queryParameters_source_read (occurrence : Fin 6) (store : Store ctx) :
    store.read (queryParameters stream highRemaining lowWidth bounded fits sameWires arrays
      output mask parity temporary occurrence).source =
      store.read (.storage (arrays.column (QueryColumns.column occurrence)).toCStorageRef) := rfl

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
