/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Core.Execution.Instrument.Comparison.History
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range

/-! # Replace the six stored table queries while retaining every other native child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Program
namespace Children

open Execution

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

private abbrev Compared {allocate : Bool} (environment : model.Environment)
    (first second : Circuit model ctx ctx allocate) :=
  Circuit.SameOutcomes environment (left := first) (right := second) (fun _ => ()) (fun _ => ())

private lemma replaceQueries_sameStore {allocate : Bool} (original : Children model ctx allocate)
    (query : Fin 6 → Circuit model ctx ctx allocate) (environment : model.Environment)
    (law : ∀ index, Compared environment (query index) (original.query index)) :
    Compared environment ({ original with query := query }).circuit original.circuit := by
  let keep (child : Circuit model ctx ctx allocate) :=
    Circuit.SameOutcomes.reflStore environment child
  have differences : Compared environment ({ original with query := query }).differences
      original.differences :=
    Circuit.SameOutcomes.seqStore environment (keep original.seed)
      (Circuit.SameOutcomes.seqStore environment (law 0) (law 1))
  have divide : Compared environment ({ original with query := query }).divide original.divide :=
    Circuit.SameOutcomes.seqStore environment (keep original.enable)
      (Circuit.SameOutcomes.seqStore environment (keep original.division)
      (keep original.clearEnable))
  have multiply : Compared environment ({ original with query := query }).multiply
    original.multiply :=
    Circuit.SameOutcomes.seqStore environment (law 2)
      (Circuit.SameOutcomes.seqStore environment (keep original.enable)
      (Circuit.SameOutcomes.seqStore environment (keep original.subtractSquare)
        (Circuit.SameOutcomes.seqStore environment (keep original.normal)
        (Circuit.SameOutcomes.seqStore environment (keep original.multiplication)
          (keep original.clearEnable)))))
  have reflection : Compared environment ({ original with query := query }).reflection
    original.reflection :=
    Circuit.SameOutcomes.seqStore environment (law 3)
      (Circuit.SameOutcomes.seqStore environment (keep original.enable)
      (Circuit.SameOutcomes.seqStore environment (keep original.clearNormal)
        (Circuit.SameOutcomes.seqStore environment (keep original.reflect)
        (keep original.clearEnable))))
  have finish : Compared environment ({ original with query := query }).finish original.finish :=
    Circuit.SameOutcomes.seqStore environment (law 4)
      (Circuit.SameOutcomes.seqStore environment (law 5) (keep original.unseed))
  exact Circuit.SameOutcomes.seqStore environment differences
    (Circuit.SameOutcomes.seqStore environment divide
      (Circuit.SameOutcomes.seqStore environment multiply
        (Circuit.SameOutcomes.seqStore environment reflection finish)))


end

end Children
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Program
