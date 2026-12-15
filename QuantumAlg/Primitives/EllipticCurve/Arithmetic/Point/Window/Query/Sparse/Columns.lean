/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program
import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Inserted

/-!
# Complete sparse query labels and retained records

The equations retain every capacity bit, flag, pool, address and external
reference. Only actually selected residue addition needs canonical operands;
inactive operands and retained high bits remain unrestricted. The complete
CQ equation consumes the same stored-array query constructor and record.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open EncodedBit Execution

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (ports : PortAssignment)

def arithmeticState (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports) : Frame.Raw capacity :=
  (Placement.layout within ports).grouping.symm
    ((((source, target), false), (false, false)), (third, retained))

lemma arithmeticState_grouping (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports) :
    (Placement.layout within ports).grouping
        (arithmeticState params within ports source target third retained) =
      ((((source, target), false), (false, false)), (third, retained)) :=
  Equiv.apply_symm_apply _ _

lemma ordinary_label (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports)
    (sourceCanonical : (enable params within ports).get (third, retained) = true →
      Arithmetic.Sparse.Canonical params source)
    (targetCanonical : (enable params within ports).get (third, retained) = true →
      Arithmetic.Sparse.Canonical params target) :
    ordinaryStep params within ports
        (arithmeticState params within ports source target third retained) =
      arithmeticState params within ports source
        (if (enable params within ports).get (third, retained) then
          Arithmetic.Sparse.ModularAddition.modularSumWord params source target else target)
        third retained := by
  change (Placement.layout within ports).grouping.symm
    (GateSpec.stepList _ ((Placement.layout within ports).grouping _)) = _
  rw [arithmeticState_grouping]
  exact congrArg (Placement.layout within ports).grouping.symm
    (Native.gates_admitted params (savedEncoding params within ports)
      (enable params within ports) source target (third, retained) sourceCanonical targetCanonical)

lemma exceptional_label (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports)
    (sourceCanonical : ((enable params within ports).get (third, retained) &&
      !(normal params within ports).get (third, retained)) = true →
        Arithmetic.Sparse.Canonical params source)
    (targetCanonical : ((enable params within ports).get (third, retained) &&
      !(normal params within ports).get (third, retained)) = true →
        Arithmetic.Sparse.Canonical params target) :
    exceptionalStep params within ports
        (arithmeticState params within ports source target third retained) =
      arithmeticState params within ports source
        (if (enable params within ports).get (third, retained) &&
          !(normal params within ports).get (third, retained) then
          Arithmetic.Sparse.ModularAddition.modularSumWord params source target else target)
        third retained := by
  change (Placement.layout within ports).grouping.symm
    (GateSpec.stepList _ ((Placement.layout within ports).grouping _)) = _
  rw [arithmeticState_grouping]
  exact congrArg (Placement.layout within ports).grouping.symm
    (Native.Exceptional.gates_admitted params (savedEncoding params within ports)
      (enable params within ports) (normal params within ports)
      (enable_normal_ne params within ports) source target (third, retained)
      sourceCanonical targetCanonical)

lemma ordinary_inactive (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports)
    (disabled : (enable params within ports).get (third, retained) = false) :
    ordinaryStep params within ports
        (arithmeticState params within ports source target third retained) =
      arithmeticState params within ports source target third retained := by
  have impossible : (enable params within ports).get (third, retained) = true → False := by
    simp only [disabled]; decide
  simpa only [disabled, Bool.false_eq_true, ↓reduceIte] using
    ordinary_label params within ports source target third retained
      (fun selected => (impossible selected).elim) (fun selected => (impossible selected).elim)

lemma exceptional_inactive (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports)
    (disabled : ((enable params within ports).get (third, retained) &&
      !(normal params within ports).get (third, retained)) = false) :
    exceptionalStep params within ports
        (arithmeticState params within ports source target third retained) =
      arithmeticState params within ports source target third retained := by
  have impossible : ((enable params within ports).get (third, retained) &&
      !(normal params within ports).get (third, retained)) = true → False := by
    simp only [disabled]; decide
  simpa only [disabled, Bool.false_eq_true, ↓reduceIte] using
    exceptional_label params within ports source target third retained
      (fun selected => (impossible selected).elim) (fun selected => (impossible selected).elim)

lemma state_retained_read (source initial final third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (Placement.subsystem within ports).wires) :
    observed.get (arithmeticState params within ports source final third retained) =
      observed.get (arithmeticState params within ports source initial third retained) := by
  apply Placement.retained_observed_same within ports _ _ ?_ observed outside
  rw [arithmeticState_grouping, arithmeticState_grouping]

lemma state_high_read (source initial final third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports) (port : WordPort) (index : Fin capacity)
    (above : Arithmetic.Sparse.width params ≤ index.val) :
    (port.bit capacity index).get
        (arithmeticState params within ports source final third retained) =
      (port.bit capacity index).get
        (arithmeticState params within ports source initial third retained) :=
  state_retained_read params within ports source initial final third retained _
    (Placement.high_payload_outside within ports port index above)

lemma enable_state (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports) :
    (enable params within ports).get (third, retained) =
      (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
        (arithmeticState params within ports source target third retained) := by
  have original := Placement.retainedPort_get within ports
    (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within))
    (Call.Phase.Enable.outside within ports (Call.Phase.Enable.capacity_pos params within))
    (arithmeticState params within ports source target third retained)
  rw [arithmeticState_grouping] at original
  exact original

lemma normal_state (source target third : Arithmetic.Sparse.Word params)
    (retained : Placement.Rest within ports) :
    (normal params within ports).get (third, retained) =
      (arithmeticState params within ports source target third retained).2.2.1 := by
  have original := Placement.savedNormal_get within ports
    (arithmeticState params within ports source target third retained)
  rw [arithmeticState_grouping] at original
  exact original

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open EncodedBit Execution

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) {ctx : RuntimeCtx .quantum}
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)

lemma body_reference (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) (environment : OracleModel.empty.Interpretation)
    (state : Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((nativeAt params within sameWires stream width bounded occurrence).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          ((QubitLayout.canonical _).basisEquiv.symm ((encoding capacity).encode state)),
            reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basisOfEqualWires (QubitLayout.canonical _).toQuantum ctx.quantumLayout sameWires
          ((QubitLayout.canonical _).basisEquiv.symm ((encoding capacity).encode
            (bodyStep params within stream width bounded occurrence state))), reference)).vec :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout sameWires
    (body params within stream width bounded occurrence) environment state _
    ((body_realizes params within stream width bounded occurrence environment).apply_encoded_ket
      state) reference

lemma body_hasRecord {services : ClassicalOracleModel} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (occurrence : Fin 6)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    MeasuredUncompute.Recompute.Hybrid.HasRecord
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false)
        (nativeAt params within sameWires stream width bounded occurrence))
      (MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
        (allowAllocation := false)
        (nativeAt params within sameWires stream width bounded occurrence))
      (fun _ => (nativeAt params within sameWires stream width bounded occurrence).matrix
        environment.quantum) environment :=
  MeasuredUncompute.Recompute.Hybrid.native_hasRecord _ environment

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open Execution EncodedBit.WindowLookup
open scoped BigOperators
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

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

lemma query_eq_inserted {services : ClassicalOracleModel} (occurrence : Fin 6) :
    query params within stream highRemaining lowWidth bounded fits sameWires arrays output mask
      parity temporary (services := services) occurrence =
    (queryParameters stream highRemaining lowWidth bounded fits sameWires arrays output mask
      parity temporary occurrence).insertedCircuit
        (nativeAt params within sameWires stream
          (highRemaining + lowWidth) bounded occurrence) := rfl

lemma query_blocks {services : ClassicalOracleModel} (occurrence : Fin 6)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (query params within stream highRemaining lowWidth bounded fits sameWires arrays
        output mask parity temporary (services := services) occurrence).Path))) :
    (((query params within stream highRemaining lowWidth bounded fits sameWires arrays
      output mask parity temporary occurrence).execute environment Reference state).block
        result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ path,
        if Instrument.retainedRecord
            ((queryParameters stream highRemaining lowWidth bounded fits sameWires arrays
              output mask parity temporary occurrence).insertedRecord (services := services)
              (nativeAt params within sameWires stream
                (highRemaining + lowWidth) bounded occurrence))
            original path = result then
          (queryParameters stream highRemaining lowWidth bounded fits sameWires arrays
            output mask parity temporary occurrence).insertedBranchOperator
              (nativeAt params within sameWires stream
                (highRemaining + lowWidth) bounded occurrence)
              original.1 path environment.quantum Reference * (state.block original).matrix *
            ((queryParameters stream highRemaining lowWidth bounded fits sameWires arrays
              output mask parity temporary occurrence).insertedBranchOperator
                (nativeAt params within sameWires stream
                  (highRemaining + lowWidth) bounded occurrence)
                original.1 path environment.quantum Reference).conjTranspose
        else 0 := by
  refine ((queryParameters stream highRemaining lowWidth bounded fits sameWires arrays output mask
    parity temporary occurrence).insertedCircuit_block_matrix
      (nativeAt params within sameWires stream (highRemaining + lowWidth) bounded occurrence)
      environment Reference state result).trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro path _
  split_ifs <;> rfl

end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
