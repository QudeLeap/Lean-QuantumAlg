/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Pattern
import all QuantumAlg.Core.Base.UnitaryCircuit

/-!
# Fixed arithmetic and static placement for the six query occurrences

Both arithmetic implementations supply concrete elementary programs and
static physical placement. The occurrence and word roles determine the
ordinary or exceptional sum. The same constructor executes the complete
whole-digit enable, selected sum and literal inverse enable in that order.
No semantic, resource, initialization or output certificate is a field.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.QueryColumns

noncomputable section

/-- Concrete point arithmetic and its actual placement into one complete query bank. -/
structure Backend (pointWidth windowWidth : Nat) where
  ordinary : PortAssignment → UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical pointWidth).toQuantum
  exceptional : PortAssignment → UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical pointWidth).toQuantum
  place : Fin 2 → UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical pointWidth).toQuantum →
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical windowWidth).toQuantum
  enable : (stream : Fin 2) → (width : Nat) → width ≤ 15 →
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical windowWidth).toQuantum
  inverseEnable : (stream : Fin 2) → (width : Nat) → width ≤ 15 →
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical windowWidth).toQuantum

namespace Backend

variable {pointWidth windowWidth : Nat} (backend : Backend pointWidth windowWidth)

/-- Exactly occurrence three selects E-and-not-N; both sums use the same assigned word ports. -/
def pointBody (occurrence : Fin 6) :
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical pointWidth).toQuantum :=
  if occurrence.val = 3 then backend.exceptional (assignment occurrence)
  else backend.ordinary (assignment occurrence)

/-- The same chronological constructor surrounds the actual selected sum by both enable words. -/
def body (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical windowWidth).toQuantum :=
  (backend.enable stream width bounded).seq
    ((backend.place stream (backend.pointBody occurrence)).seq
      (backend.inverseEnable stream width bounded))

/-- Every event of all three actual words is retained in chronological order. -/
lemma body_eventTrace (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (occurrence : Fin 6) :
    (backend.body stream width bounded occurrence).eventTrace =
      (backend.enable stream width bounded).eventTrace ++
        ((backend.place stream (backend.pointBody occurrence)).eventTrace ++
          (backend.inverseEnable stream width bounded).eventTrace) := by
  rw [body, UnitaryCircuit.seq_eventTrace, UnitaryCircuit.seq_eventTrace]

end Backend

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.QueryColumns
