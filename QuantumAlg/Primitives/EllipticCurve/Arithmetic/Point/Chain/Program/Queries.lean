/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Core.Execution.Instrument.Comparison.History

/-! # Preserve the complete stored state when the six real queries use lexical scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Chain.Program.Children

open Execution

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

private def place (child : Circuit model ctx ctx false) : Circuit model ctx ctx true :=
  Circuit.embed (ContextEmbedding.identity ctx) child

/-- Permit the six finite query scopes and keep each other child as its original execution. -/
def withScopedQueries (original : Children model ctx false)
    (query : Fin 6 → Circuit model ctx ctx true) : Children model ctx true where
  seed := place original.seed
  unseed := place original.unseed
  query := query
  enable := place original.enable
  clearEnable := place original.clearEnable
  division := place original.division
  multiplication := place original.multiplication
  subtractSquare := place original.subtractSquare
  normal := place original.normal
  clearNormal := place original.clearNormal
  reflect := place original.reflect

private abbrev SameStore (environment : model.Environment)
    (left : Circuit model ctx ctx true) (right : Circuit model ctx ctx false) :=
  Circuit.SameOutcomes environment (left := left) (right := right) (fun _ => ()) (fun _ => ())

private lemma exactPlacement (environment : model.Environment)
  (child : Circuit model ctx ctx false) :
    SameStore environment (place child) child :=
  Circuit.SameOutcomes.map environment (Circuit.SameOutcomes.embedIdentity environment child)
    (fun _ => ())

private lemma seq_store {environment : model.Environment}
    {leftHead leftTail : Circuit model ctx ctx true} {rightHead rightTail : Circuit model ctx ctx
      false}
    (head : SameStore environment leftHead rightHead) (tail : SameStore environment leftTail
      rightTail) :
    SameStore environment (leftHead.seq leftTail) (rightHead.seq rightTail) :=
  Circuit.SameOutcomes.map environment (Circuit.SameOutcomes.seq environment head tail) (fun _ =>
    ())

/-- The six scopes preserve the complete joint state including its incoming Reference and history.
-/
lemma withScopedQueries_sameStore (original : Children model ctx false)
    (query : Fin 6 → Circuit model ctx ctx true) (environment : model.Environment)
    (law : ∀ index, SameStore environment (query index) (original.query index)) :
    SameStore environment (original.withScopedQueries query).circuit original.circuit := by
  let keep (child : Circuit model ctx ctx false) := exactPlacement environment child
  have differences : SameStore environment (original.withScopedQueries query).differences
      original.differences :=
    seq_store (keep original.seed) (seq_store (law 0) (law 1))
  have divide : SameStore environment (original.withScopedQueries query).divide original.divide :=
    seq_store (keep original.enable) (seq_store (keep original.division)
      (keep original.clearEnable))
  have multiply : SameStore environment (original.withScopedQueries query).multiply
    original.multiply :=
    seq_store (law 2) (seq_store (keep original.enable)
      (seq_store (keep original.subtractSquare) (seq_store (keep original.normal)
        (seq_store (keep original.multiplication) (keep original.clearEnable)))))
  have reflection : SameStore environment (original.withScopedQueries query).reflection
    original.reflection :=
    seq_store (law 3) (seq_store (keep original.enable)
      (seq_store (keep original.clearNormal) (seq_store (keep original.reflect)
        (keep original.clearEnable))))
  have finish : SameStore environment (original.withScopedQueries query).finish original.finish :=
    seq_store (law 4) (seq_store (law 5) (keep original.unseed))
  exact seq_store differences (seq_store divide (seq_store multiply (seq_store reflection finish)))

end

end Chain.Program.Children
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
