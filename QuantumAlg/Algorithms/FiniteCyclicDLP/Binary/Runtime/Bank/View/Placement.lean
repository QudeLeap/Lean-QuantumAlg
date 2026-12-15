/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Placement

/-! # Placement of the actual paid programs in the two viewed phase banks -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

variable {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (opened : ExponentView geometry ctx)
    (leftCells rightCells : Cells opened.viewed (bankWorkShapes geometry.orderWidth))
    (leftDistinct : leftCells.Distinct) (rightDistinct : rightCells.Distinct)

private lemma phaseFirstFits (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    geometry.orderWidth + 1 ≤ opened.first.count := opened.firstWidth.symm ▸ fits

private lemma phaseSecondFits (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    geometry.orderWidth + 1 ≤ opened.second.count := opened.secondWidth.symm ▸ fits

private def phaseFirstBank (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (qubits : ∀ port : Fin opened.first.count, (opened.first.layout.wire port).dimension = 2) :
    Bank (bankLocalContext opened.first leftCells leftDistinct) geometry.orderWidth :=
  bankInLocalContext opened.first leftCells leftDistinct (phaseFirstFits opened fits) qubits

private def phaseSecondBank (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (qubits : ∀ port : Fin opened.second.count, (opened.second.layout.wire port).dimension = 2) :
    Bank (bankLocalContext opened.second rightCells rightDistinct) geometry.orderWidth :=
  bankInLocalContext opened.second rightCells rightDistinct (phaseSecondFits opened fits) qubits

private lemma phaseBankSeparate
    (apart : List.Disjoint (bankLocalContext opened.first leftCells leftDistinct).keys
      (bankLocalContext opened.second rightCells rightDistinct).keys) :
    RuntimeCtx.StorageDisjoint (bankLocalContext opened.first leftCells leftDistinct)
      (bankLocalContext opened.second rightCells rightDistinct) :=
  bankPairSeparate (leftChild_present opened.first leftCells leftDistinct)
    (rightChild_present opened.second rightCells rightDistinct) apart

/-- Place the two actual paid banks as independent children on the supplied owned view. -/
def placePhaseBanks (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (leftQubits : ∀ port : Fin opened.first.count,
      (opened.first.layout.wire port).dimension = 2)
    (rightQubits : ∀ port : Fin opened.second.count,
      (opened.second.layout.wire port).dimension = 2)
    (apart : List.Disjoint (bankLocalContext opened.first leftCells leftDistinct).keys
      (bankLocalContext opened.second rightCells rightDistinct).keys) :
    BankPlacement (phaseBankSeparate opened leftCells rightCells leftDistinct rightDistinct apart)
      (phaseFirstBank opened leftCells leftDistinct fits leftQubits)
      (phaseSecondBank opened rightCells rightDistinct fits rightQubits) opened.viewed :=
  placePaidBanks opened.first opened.second leftCells rightCells leftDistinct rightDistinct
    (phaseFirstFits opened fits) (phaseSecondFits opened fits) leftQubits rightQubits apart

section CanonicalView

variable (geometry : Geometry) {ctx : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (entry : ctx.entries = before ++ .ownedLayout key geometry.layout :: after)

private abbrev scopeOfPhases : ExponentView geometry ctx :=
  openExponentView geometry ctx before after key entry


private lemma leftQubits
    (port : Fin (scopeOfPhases geometry before after key entry).first.count) :
    ((scopeOfPhases geometry before after key entry).first.layout.wire port).dimension = 2 := rfl

private lemma rightQubits
    (port : Fin (scopeOfPhases geometry before after key entry).second.count) :
    ((scopeOfPhases geometry before after key entry).second.layout.wire port).dimension = 2 := rfl

end CanonicalView

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
