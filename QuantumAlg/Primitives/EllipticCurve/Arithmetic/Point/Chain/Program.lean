/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# The six-query point-operation chronology

Fixed arithmetic programs execute on one common ambient context. The
allocation permission belongs to their instruction language and does not
allocate storage. Every query and measured arithmetic call retains its full
path. The square follows the third query's complete unlookup; the normal
selector is formed only afterwards and survives the exceptional query.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain

namespace Program

noncomputable section

/-- Actual fixed children on one ambient, including all measured query and call syntax. -/
structure Children (model : ExecutionModel) (ctx : RuntimeCtx model.kind)
    (allowAllocation : Bool) where
  seed : Circuit model ctx ctx allowAllocation
  unseed : Circuit model ctx ctx allowAllocation
  query : Fin 6 → Circuit model ctx ctx allowAllocation
  enable : Circuit model ctx ctx allowAllocation
  clearEnable : Circuit model ctx ctx allowAllocation
  division : Circuit model ctx ctx allowAllocation
  multiplication : Circuit model ctx ctx allowAllocation
  subtractSquare : Circuit model ctx ctx allowAllocation
  normal : Circuit model ctx ctx allowAllocation
  clearNormal : Circuit model ctx ctx allowAllocation
  reflect : Circuit model ctx ctx allowAllocation

namespace Children

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
  (children : Children model ctx allowAllocation)

/-- Paid preparation precedes the two complete first-difference queries. -/
def differences : Circuit model ctx ctx allowAllocation :=
  children.seed.seq ((children.query 0).seq (children.query 1))

/-- The temporary enable surrounds the complete measured division call. -/
def divide : Circuit model ctx ctx allowAllocation :=
  children.enable.seq (children.division.seq children.clearEnable)

/-- The third unlookup finishes before the selected square, normal test and measured product. -/
def multiply : Circuit model ctx ctx allowAllocation :=
  (children.query 2).seq
    (children.enable.seq
      (children.subtractSquare.seq
        (children.normal.seq (children.multiplication.seq children.clearEnable))))

/-- The exceptional query retains the normal predicate until its actual inverse test. -/
def reflection : Circuit model ctx ctx allowAllocation :=
  (children.query 3).seq
    (children.enable.seq
      (children.clearNormal.seq (children.reflect.seq children.clearEnable)))

/-- The two final complete queries precede the fixed preparation's actual reverse. -/
def finish : Circuit model ctx ctx allowAllocation :=
  (children.query 4).seq ((children.query 5).seq children.unseed)

/-- One complete six-query composition, independent of arithmetic width and implementation. -/
def circuit : Circuit model ctx ctx allowAllocation :=
  children.differences.seq
    (children.divide.seq
      (children.multiply.seq (children.reflection.seq children.finish)))

/-- Count every stored child and all nineteen sequence constructors, independently of outcomes. -/
lemma circuit_size :
    children.circuit.size = 19 + children.seed.size + children.unseed.size +
      (children.query 0).size + (children.query 1).size + (children.query 2).size +
      (children.query 3).size + (children.query 4).size + (children.query 5).size +
      3 * children.enable.size + 3 * children.clearEnable.size +
      children.division.size + children.multiplication.size + children.subtractSquare.size +
      children.normal.size + children.clearNormal.size + children.reflect.size := by
  simp only [circuit, differences, divide, multiply, reflection, finish, Circuit.circuit_seq_size]
  omega

end Children

end

end Program

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain
