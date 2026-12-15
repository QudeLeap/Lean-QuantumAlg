/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv

/-! # Complete right association of four actual circuit sections

All four circuits are arbitrary opaque inputs. Their intermediate contexts
and allocation permission are retained. The original two associations prove
the whole weighted execution, path bijection, ordered events, depth and both
space peaks together. No circuit or state interpretation is replaced.
-/

namespace QuantumAlg.Circuit

noncomputable section

variable {model : ExecutionModel} {allowAllocation : Bool}
  {pre middle₁ middle₂ middle₃ post : RuntimeCtx model.kind}
  (first : Circuit model pre middle₁ allowAllocation)
  (second : Circuit model middle₁ middle₂ allowAllocation)
  (third : Circuit model middle₂ middle₃ allowAllocation)
  (fourth : Circuit model middle₃ post allowAllocation)

/-- Two exact associations of arbitrary actual circuits retain every operational field. -/
private def seqFourRightOperationalEquiv :
    OperationalEquiv (((first.seq second).seq third).seq fourth)
      (first.seq (second.seq (third.seq fourth))) :=
  (seqAssocOperationalEquiv (first.seq second) third fourth).trans
    (seqAssocOperationalEquiv first second (third.seq fourth))

/-- The complete returned path keeps all four original coordinates in literal order. -/
private lemma seqFourRightOperationalEquiv_path
    (firstPath : first.Path) (secondPath : second.Path)
    (thirdPath : third.Path) (fourthPath : fourth.Path) :
    (seqFourRightOperationalEquiv first second third fourth).path
        (((firstPath, secondPath), thirdPath), fourthPath) =
      (firstPath, (secondPath, (thirdPath, fourthPath))) := rfl

end

end QuantumAlg.Circuit
