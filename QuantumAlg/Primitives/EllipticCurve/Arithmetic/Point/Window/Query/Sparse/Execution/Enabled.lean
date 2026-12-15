/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Parameters
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Frame
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Classical.Oracle
import all QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.Gate.Unitary
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Core.Base.Oracle.Model
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.UnitaryCircuit.Construction
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.Full
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Util.Logic.Ite
import all QuantumAlg.Util.Matrix.Contribution

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Queries

/-! # The actual enabled query through complete retained component records

The first two queries and the native enabling program keep the original input
Store, persistent hidden state, arbitrary Reference and complete chronological
History. The first component equation is proved internally from its actual
two-query law. Its pointwise contribution is separate from execution.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

/-- The first two real queries append their actual chronological Path. -/
def twoQueryRetainedRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    Store ctx × (services.HiddenState ×
      (History × (input.twoQueryCode physical (services := services)).Path)) :=
  Instrument.retainedRecord (services := services) (ctx := ctx)
    (Path := (input.twoQueryCode physical (services := services)).Path)
    (History := History) (input.twoQueryRecord physical) original paths

/-- Their true chronological operator reads the actual input Store. -/
def twoQueryRetainedOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    HilbertOperator (ctx.register.prod Reference) :=
  input.twoQueryOperator physical environment Reference original.1 paths

/-- The actual first two queries satisfy the full retained equation at every finite History. -/
lemma original_two_query_retained_blocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.twoQueryCode physical (services := services)).Path))) :
    (((input.twoQueryCode physical).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1,
          if input.twoQueryRetainedRecord physical original paths = result then
            input.twoQueryRetainedOperator physical environment Reference original paths *
              (state.block original).matrix *
              (input.twoQueryRetainedOperator physical environment Reference original
                paths).conjTranspose
          else 0 := by
  dsimp (config := { instances := true }) only
    [twoQueryRetainedRecord, twoQueryRetainedOperator]
  have actual := input.original_two_query_blocks physical environment Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro paths _
  exact ite_decisions_irrel _ _ _ _

/-- The native append returns the same full Store, hidden state and chronological History. -/
lemma enabledQueryRetainedRecord_coordinates {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (nativeOutcome : Unit) :
    (let next := nativeRetainedRecord (services := services) physical
      (Enable.program capacity physical.stream physical.width physical.widthBound)
      (input.twoQueryRetainedRecord physical original paths) nativeOutcome
     (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))) =
      input.enabledQueryOriginal physical original paths := by
  rfl

/-- The actual native operator uses the first two queries' real output Store. -/
lemma enabledQueryRetainedOperator_coordinates
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (nativeOutcome : Unit) :
    nativeRetainedOperator (services := services) physical
        (Enable.program capacity physical.stream physical.width physical.widthBound)
        environment Reference (input.twoQueryRetainedRecord physical original paths)
        nativeOutcome *
      input.twoQueryRetainedOperator physical environment Reference original paths =
        input.enabledQueryOperator physical environment Reference original.1 paths := by
  rfl

lemma original_enabled_query_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.enabledQueryCode physical (services := services)).Path))) :
    (((input.enabledQueryCode physical).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1,
          ∑ _ : Unit,
            if input.enabledQueryOriginal physical original paths = result then
              input.enabledQueryOperator physical environment Reference original.1 paths *
                (state.block original).matrix *
                (input.enabledQueryOperator physical environment Reference original.1
                  paths).conjTranspose
            else 0 := by
  let program := Enable.program capacity physical.stream physical.width physical.widthBound
  have combined := original_sequence_native_blocks (services := services) physical program
    (input.twoQueryCode physical (services := services))
    (input.twoQueryRetainedRecord physical (services := services))
    (input.twoQueryRetainedOperator physical (services := services) environment)
    environment (input.original_two_query_retained_blocks physical environment)
    Reference state result
  refine combined.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro paths _
  apply Finset.sum_congr rfl
  intro nativeOutcome _
  exact QuantumAlg.MatrixFibers.retained_contribution_congr
    (input.enabledQueryRetainedRecord_coordinates physical original paths nativeOutcome)
    (input.enabledQueryRetainedOperator_coordinates physical environment Reference original
      paths nativeOutcome)
    (state.block original).matrix result

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
