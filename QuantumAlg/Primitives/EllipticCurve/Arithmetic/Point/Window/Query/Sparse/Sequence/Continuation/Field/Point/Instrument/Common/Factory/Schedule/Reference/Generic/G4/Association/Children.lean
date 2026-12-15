/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Association.Four
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program

/-! # Exposing a sequential preparation inside the common point chronology -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain
namespace Program.Children

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- Splitting the actual seed retains every child, path and execution resource. -/
def seedSeqOperationalEquiv (children : Program.Children model ctx allowAllocation)
    (before after : Circuit model ctx ctx allowAllocation) :
    Circuit.OperationalEquiv
      ({ children with seed := before.seq after } :
        Program.Children model ctx allowAllocation).circuit
      (before.seq (after.seq
        (((children.query 0).seq (children.query 1)).seq
          (children.divide.seq
            (children.multiply.seq (children.reflection.seq children.finish)))))) := by
  exact Circuit.seqFourRightOperationalEquiv before after
    ((children.query 0).seq (children.query 1))
    (children.divide.seq
      (children.multiply.seq (children.reflection.seq children.finish)))

/-- All four original coordinates retain the literal chronological association. -/
lemma seedSeqOperationalEquiv_path
    (children : Program.Children model ctx allowAllocation)
    (before after : Circuit model ctx ctx allowAllocation)
    (beforePath : before.Path) (afterPath : after.Path)
    (queryPath : ((children.query 0).seq (children.query 1)).Path)
    (restPath : (children.divide.seq
      (children.multiply.seq (children.reflection.seq children.finish))).Path) :
    (seedSeqOperationalEquiv children before after).path
      (((beforePath, afterPath), queryPath), restPath) =
      (beforePath, (afterPath, (queryPath, restPath))) := rfl

end

end Program.Children
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain
