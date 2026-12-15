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
import all QuantumAlg.Core.Base.Layout.Quantum
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Core.Base.Oracle.Model
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Completion.Operators
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Complete actual native CQ execution with every retained classical coordinate. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Source.GenericConditionalCQ

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    {Reference : Register} {History : Type}
    (labels : (Store ctx × (services.HiddenState × History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)

def nativeBlocks (environment : (Call.Control.model services).Environment) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.source.clearedDivisionCode data.physical (services := services)).Path))) →
        HilbertOperator (ctx.register.prod Reference) := by
  classical
  exact fun result =>
    ∑ original, ∑ paths, ∑ outcome, ∑ _ : Unit,
      if data.source.fullClearedRecord (services := services) data.physical
          (History := History) original paths outcome = result then
        nativeContribution (params := params) (capacity := capacity)
          (highRemaining := highRemaining) (lowWidth := lowWidth) (ctx := ctx)
          (bounded := bounded) (services := services) (Reference := Reference) (History := History)
          data environment state original paths outcome
      else 0

end Query.Sparse.Source.GenericConditionalCQ
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Source.GenericConditionalCQ

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    {Reference : Register} {History : Type}
    (labels : (Store ctx × (services.HiddenState × History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)

lemma native_blocks_actual (environment : (Call.Control.model services).Environment)
    [Fintype History] (state : State ctx Reference (services.HiddenState × History)) :
    (fun result => (((data.source.clearedDivisionCode data.physical (services := services)).execute
      environment Reference state).block result).matrix) = nativeBlocks data environment state := by
  classical
  funext result
  have actual := data.source.original_full_cleared_blocks (services := services) data.physical
    environment Reference (History := History) state result
  dsimp only [nativeBlocks, nativeContribution, WindowProgramData.fullNativeOperator]
  exact actual

end Query.Sparse.Source.GenericConditionalCQ
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
