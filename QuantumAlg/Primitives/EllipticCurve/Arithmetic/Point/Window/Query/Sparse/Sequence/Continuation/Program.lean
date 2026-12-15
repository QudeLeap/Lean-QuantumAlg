/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint
import all QuantumAlg.Core.Base.UnitaryCircuit.Adjoint
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program.Unseed

/-!
# The actual fixed Sparse point-operation program

The existing division and third-query prefix consumes an already seeded
numerical input. The separate original forward seed and digit Hadamard
are connected by the window chronology. Its actual returned context is
reused by the square, measured multiplication, exceptional query,
reflection and last two queries. The last child is the actual native
adjoint of that same original seed.
No allocation, table loader, new sampler or replacement bank is inserted.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section
open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

variable {services : ClassicalOracleModel}

/-- The native selected square precedes the real normal test and complete measured Call. -/
def multiplicationSuffixCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.physical.native
    (Enable.program capacity data.physical.stream data.physical.width
      data.physical.widthBound)).seq
    ((data.physical.native (SubtractSquare.program data.physical)).seq
      (((data.physical.native (Chain.Normal.program capacity)).seq
        (data.physical.code .multiplication)).seq
          (data.physical.native
            (Enable.program capacity data.physical.stream data.physical.width
              data.physical.widthBound))))

/-- The exceptional query precedes the inverse normal test and actual native reflection. -/
def fourthReflectionCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.source.code params data.physical.within 3).seq
    ((data.physical.native
      (Enable.program capacity data.physical.stream data.physical.width
        data.physical.widthBound)).seq
      ((data.physical.native (Chain.Normal.inverseProgram capacity)).seq
        ((Reflection.Sparse.code params data.physical.within data.physical).seq
          (data.physical.native
            (Enable.program capacity data.physical.stream data.physical.width
              data.physical.widthBound)))))

/-- Both original final paid queries precede the actual reverse seed on that same context. -/
def finalQueriesCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.source.code params data.physical.within 4).seq
    ((data.source.code params data.physical.within 5).seq
      (data.physical.native data.unseedPointProgram))

/-- One original division prefix and the actual remaining children form the full point program. -/
def completePointCode : Circuit (Call.Control.model services) ctx ctx false :=
  ((data.divisionThenThirdCode (services := services)).seq
    (data.multiplicationSuffixCode (services := services))).seq
      ((data.fourthReflectionCode (services := services)).seq
        (data.finalQueriesCode (services := services)))

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
