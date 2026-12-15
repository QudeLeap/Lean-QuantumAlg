/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Reset
import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Sparse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Stored.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports

/-! # Native mask correction on a placed data register with an arbitrary reference -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
noncomputable section

open Execution (Store basisOfEqualWires unitaryOfEqualWires_matrix)
open EncodedBit.WindowLookup (measuredEncodedBasis resultConstant)

open MeasuredUncompute.Recompute

private lemma native_seq_matrix {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (EncodedBit.StoredPhase.nativeAt physical same (first.seq second)).matrix environment =
      (EncodedBit.StoredPhase.nativeAt physical same second).matrix environment *
        (EncodedBit.StoredPhase.nativeAt physical same first).matrix environment := by
  simp only [EncodedBit.StoredPhase.nativeAt, unitaryOfEqualWires_matrix,
    UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

lemma actual_phase_operator (kind : Kind)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx) :
    physical.phaseOperator kind environment store =
      (EncodedBit.StoredPhase.nativeAt (QubitLayout.canonical _) physical.sameWires
        (Phase.Window.program params physical.within physical.odd (physical.selector kind).bit
          (physical.selector_phase_outside kind) (physical.selector kind).outsideTarget
          (resultConstant (store.read (.storage physical.results.mask.toCStorageRef))))).matrix
            environment.quantum := by
  have maskRead := Hybrid.Mask.phaseRecord_other (services := services)
    physical.frame.physical physical.frame.sameWires (physical.frame.words .numerator)
    (.storage physical.results.mask.toCStorageRef) physical.scratch store
    (.storage physical.results.mask.toCStorageRef) separate (allowAllocation := false)
  simp only [Parameters.phaseOperator, Hybrid.operator, Hybrid.lastOperator,
    Hybrid.firstOperator, Hybrid.firstRecord, Circuit.sequenceStoreRecord,
    Parameters.nativeRecord, Hybrid.nativeRecord, Parameters.nativeOperator]
  simp only [Hybrid.Mask.phaseOperator, Hybrid.Mask.negativeOperator]
  rw [maskRead]
  rw [← Phase.Stored.Window.branch_program params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind)
    (physical.selector kind).outsideTarget]
  simp only [native_seq_matrix, MeasuredUncompute.Recompute.program]
  simp only [Parameters.frame, ← physical.selector_window kind,
    Parameters.phaseProgram, Parameters.phaseReverseProgram]
  simp only [mul_assoc]
  rfl

private lemma vector_reindex_smul {Source Target : Register}
    (coordinates : Source.Index ≃ Target.Index) (scalar : ℂ) (vector : HilbertVector Source) :
    HilbertVector.reindex coordinates (scalar • vector) =
      scalar • HilbertVector.reindex coordinates vector := by
  ext index
  rfl

private lemma reindexed_scalar_ket {Source Target : Register}
    (coordinates : Source.Index ≃ Target.Index) (operator : UnitaryOperator Source)
    (basis : Source.Index) (scalar : ℂ)
    (actual : operator.applyVec (NormalizedVector.ket basis).vec =
      scalar • (NormalizedVector.ket basis).vec) :
    (UnitaryOperator.reindex coordinates operator).applyVec
      (NormalizedVector.ket (coordinates basis)).vec =
      scalar • (NormalizedVector.ket (coordinates basis)).vec := by
  have transported := congrArg (HilbertVector.reindex coordinates) actual
  rw [← UnitaryOperator.reindex_applyVec, vector_reindex_smul,
    HilbertVector.reindex_ket] at transported
  exact transported

private lemma placed_scalar_reference {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (program : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) (state : Data) (scalar : ℂ)
    (actual : program.applyVec environment
      (NormalizedVector.ket (physical.basisEquiv.symm (encoding.encode state))).vec =
        scalar • (NormalizedVector.ket
          (physical.basisEquiv.symm (encoding.encode state))).vec)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((EncodedBit.StoredPhase.nativeAt physical sameWires program).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (measuredEncodedBasis physical sameWires state, reference)).vec =
      scalar • (NormalizedVector.ket (R := ctx.register.prod Reference)
        (measuredEncodedBasis physical sameWires state, reference)).vec := by
  let coordinates := basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
  have transported := reindexed_scalar_ket
    (Source := physical.toQuantum.register) (Target := ctx.register)
    coordinates (program.matrix environment)
    (physical.basisEquiv.symm (encoding.encode state)) scalar actual
  have placement : (EncodedBit.StoredPhase.nativeAt physical sameWires program).matrix environment =
      UnitaryOperator.reindex coordinates (program.matrix environment) :=
    unitaryOfEqualWires_matrix physical.toQuantum ctx.quantumLayout sameWires environment program
  have placed := (congrArg (fun operator : UnitaryOperator ctx.register => operator.applyVec
    (NormalizedVector.ket (R := ctx.register)
      (measuredEncodedBasis physical sameWires state)).vec) placement).trans transported
  exact Phase.Sparse.reference_ket (EncodedBit.StoredPhase.nativeAt physical sameWires program)
    environment _ scalar placed reference

lemma actual_phase_reference (kind : Kind)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity) (clean : Frame.numerator state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (admitted : (physical.selector kind).bit.get state.1 = true →
      Arithmetic.Sparse.Canonical params (Phase.Sparse.source params state.1))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.phaseOperator kind environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state, reference)).vec =
      WalshHadamard.walshSign
        (resultConstant (store.read (.storage physical.results.mask.toCStorageRef)))
        (Phase.Sparse.savedWord params physical.within (physical.selector kind).bit state.1) •
        (NormalizedVector.ket (R := ctx.register.prod Reference)
          (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state,
            reference)).vec := by
  have action := Phase.Window.program_applyVec params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind)
    (physical.selector kind).outsideTarget environment.quantum state
    (resultConstant (store.read (.storage physical.results.mask.toCStorageRef)))
    clean flags admitted
  have placed := placed_scalar_reference (encoding := Window.encoding capacity)
    (ctx := ctx) (QubitLayout.canonical _) physical.sameWires
    (Phase.Window.program params physical.within physical.odd (physical.selector kind).bit
      (physical.selector_phase_outside kind) (physical.selector kind).outsideTarget
      (resultConstant (store.read (.storage physical.results.mask.toCStorageRef))))
    environment.quantum state _ action reference
  have operators := actual_phase_operator physical kind separate environment store
  exact (congrArg (fun operator : UnitaryOperator ctx.register => HilbertOperator.applyVec
    (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) :
      HilbertOperator (ctx.register.prod Reference))
    (NormalizedVector.ket (R := ctx.register.prod Reference)
      (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state, reference)).vec)
    operators).trans placed

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
