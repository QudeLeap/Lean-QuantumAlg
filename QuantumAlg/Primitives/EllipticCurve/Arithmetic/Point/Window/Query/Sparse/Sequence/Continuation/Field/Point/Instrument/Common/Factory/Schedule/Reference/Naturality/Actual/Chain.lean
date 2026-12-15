/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.Naturality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.SparseCall
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Queries
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared

/-! # All actual child laws of the original sparse common Chain

The same original WindowProgramData supplies all eleven fields internally.
Exactly one real Seed/H precedes the six original table queries. Both measured
Calls, original native clear lists, sparse reflection and single unseed keep
their literal chronology and complete paths
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution EncodedBit

private lemma common_tail_reference_natural {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment) :
    let children := data.commonChainChildren (services := services)
    ReferenceNatural children.subtractSquare environment ∧
      ReferenceNatural children.normal environment ∧
      ReferenceNatural children.clearNormal environment ∧
      ReferenceNatural children.reflect environment := by
  intro children
  have nativeNatural (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
      ReferenceNatural (data.physical.native program) environment :=
    unitary_reference_natural
      (StoredPhase.nativeAt (QubitLayout.canonical _) data.physical.sameWires program) environment
  exact ⟨nativeNatural (SubtractSquare.program data.physical),
    nativeNatural (Chain.Normal.program capacity),
    nativeNatural (Chain.Normal.inverseProgram capacity),
    unitary_reference_natural
      (Reflection.Sparse.native params data.physical.within data.physical) environment⟩

private lemma common_prep_reference_natural {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment) :
    let children := data.commonChainChildren (services := services)
    ReferenceNatural children.unseed environment ∧
      ReferenceNatural children.enable environment ∧
      ReferenceNatural children.clearEnable environment := by
  intro children
  have nativeNatural (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
      ReferenceNatural (data.physical.native program) environment :=
    unitary_reference_natural
      (StoredPhase.nativeAt (QubitLayout.canonical _) data.physical.sameWires program) environment
  exact ⟨nativeNatural data.unseedPointProgram,
    nativeNatural (Enable.program capacity data.physical.stream
      data.physical.width data.physical.widthBound),
    nativeNatural (Enable.inverseProgram capacity data.physical.stream
      data.physical.width data.physical.widthBound)⟩

/-- The actual complete six-query Chain supplies all covariance laws from its original data. -/
private lemma commonChainCode_reference_natural {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment) :
    ReferenceNatural (data.commonChainCode (services := services)) environment := by
  let children := data.commonChainChildren (services := services)
  have tail := common_tail_reference_natural data environment
  have prepared := common_prep_reference_natural data environment
  have seedNatural : ReferenceNatural children.seed environment :=
    (unitary_reference_natural (Seed.native data.physical) environment).seq
      (unitary_reference_natural
        (Sequence.digitH data.source.sameWires data.source.stream
          (data.source.highRemaining + data.source.lowWidth) data.source.bounded) environment)
  have queryNatural (occurrence : Fin 6) :
      ReferenceNatural (children.query occurrence) environment :=
    data.source.code_reference_natural params data.physical.within occurrence environment
  have divisionNatural : ReferenceNatural children.division environment :=
    data.physical.code_reference_natural .division environment
  have multiplicationNatural : ReferenceNatural children.multiplication environment :=
    data.physical.code_reference_natural .multiplication environment
  exact @Chain.Program.Children.circuit_reference_natural AlgorithmGate.model .empty
    BitWord.model services ctx false children environment seedNatural prepared.1 queryNatural
    prepared.2.1 prepared.2.2 divisionNatural multiplicationNatural tail.1
    tail.2.1 tail.2.2.1 tail.2.2.2

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
