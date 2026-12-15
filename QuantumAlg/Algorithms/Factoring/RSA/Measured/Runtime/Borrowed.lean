/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Core.Execution.Borrowed
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Algorithm.Borrowed

/-!
# Complete borrowed restoration of the actual stored-modulus RSA parent

The caller's modulus is an existing classical input. Its borrowed classical
and Reference correlations follow from restoration of the same actual run.
The initial context has no quantum wires, so the proof requires no extra
borrowed quantum restoration assumption.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

variable [configuration : Configuration]

variable {environment : Model.Environment}

open Execution
open EkeraHastadStyle.Canonical

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

include noQuantum in
omit configuration in
private lemma incoming_noBorrowedQuantum : base.borrowedQuantumWires = [] := by
  have subset := base.borrowedQuantumWires_sublist
  rw [noQuantum] at subset
  exact List.sublist_nil.mp subset

/-- The actual parent code restores the complete borrowed classical-reference state. -/
lemma code_borrowedRestored (input : Input N) (count : Nat)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History)) :
    (run base noQuantum N modulus input count).code.BorrowedRestored Reference state
      ((run base noQuantum N modulus input count).code.execute environment Reference state) :=
  Circuit.borrowedRestored_of_noBorrowedQuantum (environment := environment)
    (run base noQuantum N modulus input count).code
    (incoming_noBorrowedQuantum base noQuantum) Reference state

/-- The complete run restores every borrowed correlation for every natural batch count. -/
lemma run_restoresBorrowed (input : Input N) (count : Nat)
    {Reference : Register}
    (original : OracleInput Model.classicalOracles base Reference) :
    (run base noQuantum N modulus input count).RestoresBorrowed environment original := by
  apply AlgorithmRun.restoresBorrowed_of_circuit (environment := environment)
  intro reference history _ state
  exact code_borrowedRestored base noQuantum N modulus input count reference state

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
