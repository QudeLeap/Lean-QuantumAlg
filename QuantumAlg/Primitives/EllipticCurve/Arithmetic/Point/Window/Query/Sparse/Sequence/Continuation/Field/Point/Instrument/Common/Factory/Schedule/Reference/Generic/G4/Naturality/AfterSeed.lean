/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program

/-! # Reference naturality after the original point preparation boundary -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain
namespace Program.Children

noncomputable section

open Execution

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}
  (children : Program.Children (.quantum gates oracles operations services) ctx allowAllocation)
  (environment : (ExecutionModel.quantum gates oracles operations services).Environment)

/-- The complete suffix consumes its real child laws without an assumption on the seed. -/
private lemma after_seed_reference_natural
    (unseedNatural : ReferenceNatural children.unseed environment)
    (queryNatural : ∀ occurrence, ReferenceNatural (children.query occurrence) environment)
    (enableNatural : ReferenceNatural children.enable environment)
    (clearEnableNatural : ReferenceNatural children.clearEnable environment)
    (divisionNatural : ReferenceNatural children.division environment)
    (multiplicationNatural : ReferenceNatural children.multiplication environment)
    (subtractSquareNatural : ReferenceNatural children.subtractSquare environment)
    (normalNatural : ReferenceNatural children.normal environment)
    (clearNormalNatural : ReferenceNatural children.clearNormal environment)
    (reflectNatural : ReferenceNatural children.reflect environment) :
    ReferenceNatural
      (((children.query 0).seq (children.query 1)).seq
        (children.divide.seq
          (children.multiply.seq (children.reflection.seq children.finish)))) environment := by
  have divideNatural := enableNatural.seq (divisionNatural.seq clearEnableNatural)
  have multiplyNatural := (queryNatural 2).seq
    (enableNatural.seq
      (subtractSquareNatural.seq
        (normalNatural.seq (multiplicationNatural.seq clearEnableNatural))))
  have reflectionNatural := (queryNatural 3).seq
    (enableNatural.seq (clearNormalNatural.seq (reflectNatural.seq clearEnableNatural)))
  have finishNatural := (queryNatural 4).seq ((queryNatural 5).seq unseedNatural)
  simpa only [divide, multiply, reflection, finish] using
    ((queryNatural 0).seq (queryNatural 1)).seq
      (divideNatural.seq (multiplyNatural.seq (reflectionNatural.seq finishNatural)))

end

end Program.Children
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain
