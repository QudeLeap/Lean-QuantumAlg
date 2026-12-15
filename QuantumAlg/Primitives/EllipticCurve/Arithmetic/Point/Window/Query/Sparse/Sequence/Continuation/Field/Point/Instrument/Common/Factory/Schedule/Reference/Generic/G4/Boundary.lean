/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Naturality.AfterSeed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Association.UnitaryBoundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Association.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.SparseCall
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Queries
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared

/-! # The unique actual H boundary of the original common Chain

Only two sequence associations expose the original Seed, single native H and
entire remaining measured Chain. They retain both Unit paths, every query and
Call record, Store, hidden state, reference, native event and resource peak.
No Stage, second H, replacement circuit or state carrier is introduced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution EncodedBit

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- The same literal program exposes its single native H through two complete path bijections. -/
private def common_chain_seed_h_tail_operational :
    let children := data.commonChainChildren (services := services)
    Circuit.OperationalEquiv (data.commonChainCode (services := services))
      ((Seed.code (services := services) data.physical).seq
        ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := false)
          (Sequence.digitH data.source.sameWires data.source.stream
            (data.source.highRemaining + data.source.lowWidth) data.source.bounded)).seq
          (((children.query 0).seq (children.query 1)).seq
            (children.divide.seq
              (children.multiply.seq (children.reflection.seq children.finish)))))) := by
  exact Chain.Program.Children.seedSeqOperationalEquiv
    (data.commonChainChildren (services := services))
    (Seed.code (services := services) data.physical)
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (Sequence.digitH data.source.sameWires data.source.stream
        (data.source.highRemaining + data.source.lowWidth) data.source.bounded))

private def common_boundary_history_map {Hidden History Original Before After : Type}
    (associate : Original ≃ Before × (Unit × After))
    (record : Hidden × ((History × Before) × After)) : Hidden × (History × Original) :=
  (record.1, (record.2.1.1, associate.symm (record.2.1.2, ((), record.2.2))))

/-- Compute the real Seed and remaining Chain around its one original operator boundary. -/
def common_chain_boundary_run
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (operator : UnitaryOperator (ctx.register.prod Reference))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    State ctx Reference
      (services.HiddenState × (History × (data.commonChainCode (services := services)).Path)) :=
  let children := data.commonChainChildren (services := services)
  let first := Seed.code (services := services) data.physical
  let last := ((children.query 0).seq (children.query 1)).seq
    (children.divide.seq (children.multiply.seq (children.reflection.seq children.finish)))
  let associate : (data.commonChainCode (services := services)).Path ≃
      first.Path × (Unit × last.Path) :=
    (data.common_chain_seed_h_tail_operational (services := services)).path
  let seeded := first.execute environment Reference state
  let rotated := seeded.applyUnitary fun _ => operator
  let finished := last.execute environment Reference rotated
  finished.mapHistory (common_boundary_history_map associate)

/-- The native operator instance is exactly the original run on every complete input state. -/
private lemma common_chain_boundary_run_native
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    data.common_chain_boundary_run environment Reference
      (UnitaryOperator.prodTensor
        ((Sequence.digitH data.source.sameWires data.source.stream
          (data.source.highRemaining + data.source.lowWidth) data.source.bounded).matrix
            environment.quantum)
        (1 : UnitaryOperator Reference)) state =
      (data.commonChainCode (services := services)).execute environment Reference state := by
  exact Circuit.OperationalEquiv.execute_unitary_boundary
    (Sequence.digitH data.source.sameWires data.source.stream
      (data.source.highRemaining + data.source.lowWidth) data.source.bounded)
    (data.common_chain_seed_h_tail_operational (services := services)) environment Reference state

private lemma common_tail_reference_natural
    (environment : (Call.Control.model services).Environment) :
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

private lemma common_prep_reference_natural
    (environment : (Call.Control.model services).Environment) :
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

/-- The true suffix after the unique H supplies every reference law from its actual children. -/
private lemma common_chain_after_h_reference_natural
    (environment : (Call.Control.model services).Environment) :
    let children := data.commonChainChildren (services := services)
    ReferenceNatural
      (((children.query 0).seq (children.query 1)).seq
        (children.divide.seq
          (children.multiply.seq (children.reflection.seq children.finish)))) environment := by
  intro children
  have tail := common_tail_reference_natural data environment
  have prepared := common_prep_reference_natural data environment
  have queryNatural (occurrence : Fin 6) :
      ReferenceNatural (children.query occurrence) environment :=
    data.source.code_reference_natural params data.physical.within occurrence environment
  have divisionNatural : ReferenceNatural children.division environment :=
    data.physical.code_reference_natural .division environment
  have multiplicationNatural : ReferenceNatural children.multiplication environment :=
    data.physical.code_reference_natural .multiplication environment
  exact @Chain.Program.Children.after_seed_reference_natural AlgorithmGate.model .empty
    BitWord.model services ctx false children environment prepared.1 queryNatural
    prepared.2.1 prepared.2.2 divisionNatural multiplicationNatural tail.1
    tail.2.1 tail.2.2.1 tail.2.2.2

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
