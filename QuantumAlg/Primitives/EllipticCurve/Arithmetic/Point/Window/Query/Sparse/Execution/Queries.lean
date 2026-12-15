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

/-! # Actual two-query matrix blocks and their chronological operator

The original pair of query programs acts on the same Store, hidden state,
History and arbitrary Reference. This source retains the complete original
two-query definition and proof; it does not assume a future execution law.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

def twoQueryOperator (environment : (Call.Control.model services).Environment)
    (Reference : Register) (store : Store ctx)
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    HilbertOperator (ctx.register.prod Reference) :=
  input.operator params physical.within 1 environment Reference
    (input.record params physical.within 0 store paths.1).1 paths.2 *
      input.operator params physical.within 0 environment Reference store paths.1

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

lemma original_two_query_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.twoQueryCode physical (services := services)).Path))) :
    ((((input.twoQueryCode physical).execute environment Reference state).block result).matrix) =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1,
          if Instrument.retainedRecord (input.twoQueryRecord physical) original paths = result then
            input.twoQueryOperator physical environment Reference original.1 paths *
              (state.block original).matrix *
              (input.twoQueryOperator physical environment Reference original.1 paths).conjTranspose
          else 0 := by
  have actual := input.actual_firstTwo_blocks params physical.within environment Reference state
    result
  refine actual.trans ?_
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro store _
  apply Finset.sum_congr rfl
  intro hidden _
  apply Finset.sum_congr rfl
  intro history _
  apply Finset.sum_congr rfl
  intro firstPath _
  apply Finset.sum_congr rfl
  intro secondPath _
  refine ite_congr_with_decisions
    (Carrier := HilbertOperator (ctx.register.prod Reference)) _ _ _ _ _ _ ?_
  rfl

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
