/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Pair.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Query

/-! # Neither paid bank spends a quantum query or a Toffoli gate -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {left right caller : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))

private lemma twoBankPreparation_quiet_zero (quiet : QuietBankEvent oracles)
    (path : (twoBankPreparation (oracles := oracles) placement borrowed).Path) :
    ResourcePool.count (quiet.inBank width)
      ((twoBankPreparation (oracles := oracles) placement borrowed).resourcePool path) = 0 := by
  exact (pair_event_count placement borrowed _ (quiet.notClassical width) path).trans
    (congrArg₂ Nat.add (first.quiet_zero quiet path.2.1) (second.quiet_zero quiet path.2.2))

/-- The coherent pair adds no query before the original full-bank oracle is used. -/
lemma twoBankPreparation_query_zero (coordinate : oracles.Coordinate)
    (path : (twoBankPreparation (oracles := oracles) placement borrowed).Path) :
    ResourcePool.count (.oracle (model := BankModel width oracles) coordinate)
      ((twoBankPreparation (oracles := oracles) placement borrowed).resourcePool path) = 0 :=
  twoBankPreparation_quiet_zero placement borrowed (.query coordinate) path

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
