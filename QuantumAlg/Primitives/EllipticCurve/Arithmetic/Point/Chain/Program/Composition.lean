/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program

/-! # Closure of a sequential invariant over the six-query chain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Chain.Program.Children

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allocate : Bool}

/-- Lift a property closed under sequential composition from the actual children. -/
lemma circuit_of_seq (children : Children model ctx allocate)
    (P : Circuit model ctx ctx allocate → Prop)
    (join : ∀ {a b}, P a → P b → P (a.seq b))
    (seed : P children.seed) (unseed : P children.unseed)
    (query : ∀ index, P (children.query index))
    (enable : P children.enable) (clearEnable : P children.clearEnable)
    (divide : P children.division) (multiply : P children.multiplication)
    (subtract : P children.subtractSquare) (normal : P children.normal)
    (clearNormal : P children.clearNormal) (reflect : P children.reflect) :
    P children.circuit :=
  join (join seed (join (query 0) (query 1)))
    (join (join enable (join divide clearEnable))
      (join (join (query 2) (join enable
        (join subtract (join normal (join multiply clearEnable)))))
        (join (join (query 3) (join enable (join clearNormal (join reflect clearEnable))))
          (join (query 4) (join (query 5) unseed)))))

end

end Chain.Program.Children
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
