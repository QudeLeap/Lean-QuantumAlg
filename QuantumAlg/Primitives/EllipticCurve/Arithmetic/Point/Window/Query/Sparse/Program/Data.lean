/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Frame
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Classical.Oracle
import all QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.Layout.Quantum
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical

/-! # Actual DATA of the sparse complete returned-matrix family. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

namespace WindowProgramData
variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

def Paths {services : ClassicalOracleModel} :=
  data.source.Outcome (services := services) 0 × data.source.Outcome (services := services) 1

end WindowProgramData
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source.WindowProgramData
variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

def fullNativeOperator {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services))
    (outcome : Call.ResetOutcome (services := services) data.physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  data.source.fullClearedOperator (services := services) data.physical environment Reference
    (History := History) original paths outcome

end Query.Sparse.Source.WindowProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
