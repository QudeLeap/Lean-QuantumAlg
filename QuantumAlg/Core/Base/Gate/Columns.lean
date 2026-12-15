/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.State.Normalized

/-! # Exact finite operator columns and their scalar amplitudes. -/

noncomputable section

namespace QuantumAlg.HilbertOperator

lemma applyVec_two {R : Register} {first second : HilbertOperator R}
    {initial middle final : HilbertVector R} {a b : ℂ}
    (firstColumn : applyVec first initial = a • middle)
    (secondColumn : applyVec second middle = b • final) :
    applyVec (second * first) initial = (a * b) • final := by
  rw [mul_applyVec, firstColumn, applyVec_smul, secondColumn, smul_smul]

end QuantumAlg.HilbertOperator

namespace QuantumAlg.HilbertOperator

lemma applyVec_two_exact {R : Register} {first second : HilbertOperator R}
    {initial middle final : HilbertVector R}
    (firstColumn : applyVec first initial = middle)
    (secondColumn : applyVec second middle = final) :
    applyVec (second * first) initial = final :=
  (mul_applyVec second first initial).trans
    ((congrArg (applyVec second) firstColumn).trans secondColumn)

end QuantumAlg.HilbertOperator

namespace QuantumAlg.HilbertOperator

lemma three_columns_label {R : Register} {Data : Type} (ket : Data → HilbertVector R)
    {first second third : HilbertOperator R} {initial loaded after final : Data}
    {clear : Data → Data} {coefficient : ℂ}
    (loader : applyVec first (ket initial) = ket loaded)
    (body : applyVec second (ket loaded) = ket after)
    (unlookup : applyVec third (ket after) = coefficient • ket (clear after))
    (cleared : clear after = final) :
    applyVec (third * second * first) (ket initial) = coefficient • ket final := by
  rw [mul_applyVec, mul_applyVec, loader, body, unlookup, cleared]

end QuantumAlg.HilbertOperator

namespace QuantumAlg.HilbertOperator

lemma three_columns_label_of_eq {R : Register} {Data : Type} (ket : Data → HilbertVector R)
    {whole first second third : HilbertOperator R} {initial loaded after final : Data}
    {clear : Data → Data} {coefficient : ℂ}
    (same : whole = third * second * first)
    (loader : applyVec first (ket initial) = ket loaded)
    (body : applyVec second (ket loaded) = ket after)
    (unlookup : applyVec third (ket after) = coefficient • ket (clear after))
    (cleared : clear after = final) :
    applyVec whole (ket initial) = coefficient • ket final :=
  (congrArg (fun operator => applyVec operator (ket initial)) same).trans
    (three_columns_label ket loader body unlookup cleared)

end QuantumAlg.HilbertOperator

end
