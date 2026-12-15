/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Program

/-!
# The actual Sparse children of the common six-query point chronology

The single seed field contains exactly the original seed and digit H.
The unseed is only the original seed adjoint. The common clear field is
the original inverse enable list at all three positions, as in the
existing common-Chain constructor. Its physical matrix agrees with the
forward list; that fact does not identify syntax, path records or cost.
The original mixed-clear literal program is unchanged.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section
open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- Every common child is the actual original program on the same physical bank and feedback. -/
def commonChainChildren :
    Chain.Program.Children (Call.Control.model services) ctx false where
  seed := data.sharedChainSeedCode
  unseed := data.physical.native data.unseedPointProgram
  query := fun occurrence => data.source.code params data.physical.within occurrence
  enable := data.physical.native (Enable.program capacity data.physical.stream
    data.physical.width data.physical.widthBound)
  clearEnable := data.physical.native (Enable.inverseProgram capacity data.physical.stream
    data.physical.width data.physical.widthBound)
  division := data.physical.code .division
  multiplication := data.physical.code .multiplication
  subtractSquare := data.physical.native (SubtractSquare.program data.physical)
  normal := data.physical.native (Chain.Normal.program capacity)
  clearNormal := data.physical.native (Chain.Normal.inverseProgram capacity)
  reflect := Reflection.Sparse.code params data.physical.within data.physical

/-- The shared chronology retains all six query paths and the two complete measured Calls. -/
def commonChainCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.commonChainChildren (services := services)).circuit


/-- Exact phase equality is transported through the original whole-bank placement only. -/
lemma sparse_inverse_clear_placed_matrix (environment : OracleModel.empty.Interpretation) :
    (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.inverseProgram capacity data.physical.stream data.physical.width
        data.physical.widthBound)).matrix environment =
    (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.program capacity data.physical.stream data.physical.width
        data.physical.widthBound)).matrix environment := by
  rw [unitaryOfEqualWires_matrix, unitaryOfEqualWires_matrix]
  exact congrArg
    (UnitaryOperator.reindex
      (R := (QubitLayout.canonical (encoding capacity).width).toQuantum.register)
      (S := ctx.register)
      (basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout data.physical.sameWires))
    (Enable.enable_program_eq_inverse_matrix capacity data.physical.stream
      data.physical.width data.physical.widthBound environment).symm

/-- Actual native Unit records retain the same complete Store, service state and History. -/
lemma sparse_inverse_clear_native_record {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History) :
    let inverse := unitaryOfEqualWires
      (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.inverseProgram capacity data.physical.stream data.physical.width
        data.physical.widthBound)
    let forward := unitaryOfEqualWires
      (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.program capacity data.physical.stream data.physical.width
        data.physical.widthBound)
    let reversed := MeasuredUncompute.Recompute.Hybrid.nativeRecord
      (services := services) (allowAllocation := false) inverse original.1
    let regular := MeasuredUncompute.Recompute.Hybrid.nativeRecord
      (services := services) (allowAllocation := false) forward original.1
    (reversed.1, (original.2.1, (original.2.2, reversed.2))) =
      (regular.1, (original.2.1, (original.2.2, regular.2))) := rfl


end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
