/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime

/-! # Fixed measured factoring code reading a borrowed modulus -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

variable (base : RuntimeCtx .quantum) (quiet : base.quantumWires = []) (N : Nat)

/-- The actual modulus occupies one borrowed typed caller location. -/
abbrev borrowedContext : RuntimeCtx .quantum :=
  base.addBorrowedInput base.canonicalFreshKey (.unsignedWord (arithmeticBits N + 1))
    base.canonicalFreshKey_fresh

/-- All native modulus operands reference the same actual caller-provided word. -/
def borrowedModulus : CInputRef (borrowedContext base N) (.unsignedWord (arithmeticBits N + 1)) :=
  .storage (CStorageRef.borrowedInputHead base base.canonicalFreshKey
    (.unsignedWord (arithmeticBits N + 1)) base.canonicalFreshKey_fresh)

include quiet in
lemma borrowedContext_empty : (borrowedContext base N).quantumWires = [] :=
  (base.quantumWires_addBorrowedInput _ _ _).trans quiet

variable {batchExtra : Nat} [Configuration batchExtra]

/-- Build the fixed measured program without inspecting a proof-side modulus witness. -/
def borrowedRun (count : Nat) :
    AlgorithmRun Model (borrowedContext base N)
      (outputContext (borrowedContext base N) (borrowedContext_empty base quiet N) N count)
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  storedRun (borrowedContext base N) (borrowedContext_empty base quiet N) N
    (borrowedModulus base N) count

/-- The original proofs apply by definitional equality to the same complete physical run. -/
lemma borrowedRun_matches (specification : Input N) (count : Nat) :
    borrowedRun base quiet N count =
      run (borrowedContext base N) (borrowedContext_empty base quiet N) N
        (borrowedModulus base N) specification count := rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
