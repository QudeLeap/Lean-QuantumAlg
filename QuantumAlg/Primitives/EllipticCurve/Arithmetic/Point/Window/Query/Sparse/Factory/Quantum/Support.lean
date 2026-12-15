module

import all QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Input
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.State
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Protection
import all
  QuantumAlg.Core.Execution.Classical.Workspace.Support
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Record
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Record.Read.Other
import all
  QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Actual paid Factory blank support through the real complete lexical source -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma factory_observed_blank_support (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape width scalarWidth))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    ∀ same : (QubitLayout.canonical (encoding width).width).toQuantum.wires =
      (Factory.Prepared.context base width scalarWidth baseCount empty).quantumLayout.wires,
    ∀ original row reference,
      row ≠ Initialization.Stored.basis (QubitLayout.canonical (encoding width).width) same
        (originalOffsetBlank
          (original.1.read (Factory.Prepared.offsetRead base width scalarWidth baseCount empty))) →
      (((Factory.Prepared.code base width scalarWidth baseCount empty services input).execute
        environment Reference state).block original).matrix
          (row, reference) (row, reference) = 0 := by
  intro same original row reference outside
  apply Factory.Prepared.code_diagonal base width scalarWidth baseCount empty services input
    environment Reference state original row reference
  rw [Query.Sparse.Factory.loaded_blank base width scalarWidth baseCount empty original.1]
  exact outside

lemma pushWorkspace_observed_blank_support {ctx : RuntimeCtx .quantum} {width : Nat}
    (Reference : Register) {History : Type} [Fintype History] (state : State ctx Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (observed : CInputRef ctx (PointEquality.RawPointShape width))
    (supported : ∀ same : (QubitLayout.canonical (encoding width).width).toQuantum.wires =
      ctx.quantumLayout.wires, ∀ original row reference,
      row ≠ Initialization.Stored.basis (QubitLayout.canonical (encoding width).width) same
        (originalOffsetBlank (original.1.read observed)) →
      (state.block original).matrix (row, reference) (row, reference) = 0) :
    ∀ same : (QubitLayout.canonical (encoding width).width).toQuantum.wires =
      (ctx.addWorkspace key shape fresh).quantumLayout.wires, ∀ returned row reference,
      row ≠ Initialization.Stored.basis (QubitLayout.canonical (encoding width).width) same
        (originalOffsetBlank (returned.1.read (observed.underWorkspace key shape fresh))) →
      ((state.pushWorkspace key shape fresh).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  intro same
  exact State.pushWorkspace_observed_support state key shape fresh observed
    (fun value row => row = Initialization.Stored.basis
      (QubitLayout.canonical (encoding width).width) same (originalOffsetBlank value))
    (supported same)

open ClassicalWorkspace in
private lemma terminal_basis_supported {outer : RuntimeCtx .quantum} {shape : CShape}
    {systemCount : Nat} (physical : QuantumLayout systemCount)
    (label : CShape.Value shape → physical.Basis)
    (Reference : Register) {History : Type} [Fintype History]
    (source : State outer Reference History) (observed : CInputRef outer shape)
    (shapes : List CShape)
    (supported : ∀ same : physical.wires = outer.quantumLayout.wires,
      ∀ original basis reference,
      basis ≠ basisOfEqualWires physical outer.quantumLayout same
        (label (original.1.read observed)) →
      (source.block original).matrix (basis, reference) (basis, reference) = 0) :
    let allocation := AllocationSource.terminalFrameFrom (Transport.id outer) rfl shapes
    ∀ same : physical.wires = allocation.1.quantumLayout.wires, ∀ returned basis reference,
      basis ≠ basisOfEqualWires physical allocation.1.quantumLayout same
        (label (returned.1.read (allocation.2.transport.liftInput observed))) →
      ((AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference shapes source).block
        returned).matrix (basis, reference) (basis, reference) = 0 := by
  induction shapes with
  | nil =>
      intro allocation same returned basis reference outside
      exact supported same returned basis reference (fun equal => outside
        (equal.trans (congrArg
          (fun input => basisOfEqualWires physical outer.quantumLayout same
            (label (returned.1.read input))) (Transport.liftInput_id observed)).symm))
  | cons nextShape shapes inductionHypothesis =>
      intro allocation same returned basis reference outside
      let previous := AllocationSource.terminalFrameFrom (Transport.id outer) rfl shapes
      have lifted : allocation.2.transport.liftInput observed =
          (previous.2.transport.liftInput observed).underWorkspace previous.1.canonicalFreshKey
            nextShape previous.1.canonicalFreshKey_fresh :=
        Transport.liftInput_underWorkspace previous.2.transport previous.1.canonicalFreshKey
          nextShape previous.1.canonicalFreshKey_fresh observed
      apply State.pushWorkspace_observed_support
        (AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference shapes source)
        previous.1.canonicalFreshKey nextShape previous.1.canonicalFreshKey_fresh
        (previous.2.transport.liftInput observed)
        (fun value basis =>
          basis = basisOfEqualWires physical previous.1.quantumLayout same (label value))
        (inductionHypothesis same) returned basis reference
      have reads := congrArg
        (fun input => basisOfEqualWires physical previous.1.quantumLayout same
          (label (returned.1.read input))) lifted
      exact fun equal => outside (equal.trans reads.symm)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame
open Execution ClassicalAlgorithms.Modular
noncomputable section

lemma runtimeBuilder_observed_support {services : ClassicalOracleModel}
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    [BitWord.Selected (.quantum gates oracles operations services)]
    {ctx : RuntimeCtx .quantum} {width window : Nat}
    (table : TableFrame ctx width (2 ^ window)) (spec : ModulusSpec width)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    {shape : CShape} (observed : CInputRef ctx shape)
    (free : ∀ key ∈ table.outputKeys, key ∉ observed.storageKeys)
    (allowed : CShape.Value shape → ctx.register.Index → Prop)
    (supported : ∀ original row reference, ¬ allowed (original.1.read observed) row →
      (state.block original).matrix (row, reference) (row, reference) = 0) :
    ∀ returned row reference, ¬ allowed (returned.1.read observed) row →
      (((table.runtimeCircuit (model := .quantum gates oracles operations services)).execute
        environment Reference state).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  classical
  intro returned row reference absent
  rw [table.runtimeCircuit_execute spec environment Reference state]
  apply ExecutionState.mapClassical_zero_of_fiber
  intro original same
  have reads : returned.1.read observed = original.1.read observed := by
    rw [← same]
    exact table.circuitRecord_read_other
      (model := .quantum gates oracles operations services) spec environment observed free
      (original.1, original.2.1)
  exact supported original row reference (by rwa [← reads])

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame
