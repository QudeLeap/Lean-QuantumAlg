/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Record

/-! # Same original input and G5 data under the actual single Window bank. -/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Division
noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
open EncodedBit WindowTables

/-- The same actual single-bank returned Store has the original G5 rows and constants. -/
private lemma factory_original_tables (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness width scalarWidth)
    (input : CInputRef base (Input.shape width scalarWidth))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (returned : Store (Factory.Prepared.context base width scalarWidth baseCount empty) ×
      (services.HiddenState × (History ×
        (Factory.Prepared.code base width scalarWidth baseCount empty services input).Path)))
    (positive : 0 < (((Factory.Prepared.code base width scalarWidth baseCount empty services
      input).execute environment Reference state).block returned).mass) :
    let frame := Factory.Prepared.tableFrame base width scalarWidth baseCount empty
    WindowTables.Outer.Preparation.Signed.Constants frame witness.curve returned.1 ∧
      WindowTables.Outer.Preparation.Signed.pairedRows witness.curve frame
        witness.instanceData.basePoint witness.instanceData.targetPoint returned.1 := by
  obtain ⟨original, live, reads⟩ := Factory.Prepared.code_supported_read
    base width scalarWidth baseCount empty services input environment
      Reference state returned positive
  have data := Source.original_large_table_data (model := StoredWordInput.model services)
    baseCount witness input environment Reference state validInput large original live
  exact Source.transported_table_metadata
    (SmallOrder.Preparation.tableFrame base width scalarWidth baseCount)
    witness.curve (Factory.Prepared.transport base width scalarWidth baseCount empty)
    original.1 returned.1 reads witness.instanceData.basePoint witness.instanceData.targetPoint
    data.1 data.2

/-- That identical actual program and returned Store retain the one original sampled offset. -/
private lemma factory_original_offset (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness width scalarWidth)
    (input : CInputRef base (Input.shape width scalarWidth))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (returned : Store (Factory.Prepared.context base width scalarWidth baseCount empty) ×
      (services.HiddenState × (History ×
        (Factory.Prepared.code base width scalarWidth baseCount empty services input).Path)))
    (positive : 0 < (((Factory.Prepared.code base width scalarWidth baseCount empty services
      input).execute environment Reference state).block returned).mass) :
    Window.Source.rawOffsetDomain witness (returned.1.read
      (Factory.Prepared.offsetRead base width scalarWidth baseCount empty)) := by
  obtain ⟨original, live, reads⟩ := Factory.Prepared.code_supported_read
    base width scalarWidth baseCount empty services input environment
      Reference state returned positive
  have data := Source.original_large_offset_data (model := StoredWordInput.model services)
    baseCount witness input environment Reference state validInput large original live
  let request := SmallOrder.Preparation.offsetRead base width scalarWidth baseCount
  exact (congrArg (Window.Source.rawOffsetDomain witness) (reads request)).mpr data

end
end Point.Window.Query.Sparse.Division
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
