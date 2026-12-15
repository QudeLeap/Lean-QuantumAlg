/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Static.Batches
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Specification
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Source

/-!
# Exact source failure law for every original declared EH input

The independent one-batch source distribution fixes its own failure mass. The
same actual finite execution performs every requested batch, complete recovery,
first-success selection and terminal physical bank cleanup. A populated output
is accepted only when it is a checked nontrivial divisor of the original
modulus. No good-key condition is needed for the exact finite law; the stronger
good-key numerical floor remains a separate theorem.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace AllKeys

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {N : Nat}

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

/-- Shared contract for finitely many declared-query factoring batches.

**Input.**
- A modulus $N > 1$, a batch count $k$ and the prescribed source environment.
  A caller with no quantum wires may hold an arbitrary external reference.
**Output.**
- Accept a divisor $d$ with $1 < d < N$. Zero batches preserve the input state. Each
  positive count requires a zero bank jointly with the reference for every result.
**Resource budget.**
- Charge storage and code for the selected count. Zero and one batch use these event and
  time bounds directly. For repeated batches the completed contract charges each extra
  pack and reset separately.
**Success.**
- Require at least $1 - q^k$, where $q$ is the failure mass of one recovered source batch.
**Source.**
- [EH17, source.tex:878-966] gives the RSA reduction. The finite retry law and cleanup
  bounds come from the declared machine proofs.
-/
def problem (input : Input N) (count : Nat) :
    Problem (model N) base (context base noQuantum N count)
      (LatticeBatchRecoveryOutput.OutputShape N) where
  Witness := Unit
  valid := fun environment _ _ => environment = sourceEnvironment input
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ output => output ∈ accepts N
  successLB := fun _ _ => ⟨1 - sourceFailure input ^ count, tsub_le_self⟩
  states := fun _ _ => [Cleanup.stateRequirement base noQuantum N count]
  resources :=
    { events := Cleanup.eventBudget N count
      resident := additionalSpace N count + base.residentSpace
      auxiliary := additionalSpace N count + base.auxiliarySpace
      codeSize := originalCompletedSize N count }
  quantumTimeLimit := Cleanup.durationBudget N Resource.Event.quantumDuration count

/-- Every original source input admits every normalized caller and external-reference extension. -/
lemma declaredFiniteAllKeys_admits (input : Input N) (count : Nat) {Reference : Register}
    (original : OracleInput (model N).classicalOracles base Reference) :
    (problem base noQuantum input count).Admits (sourceEnvironment input) () original :=
  ⟨rfl, trivial⟩

end

end AllKeys
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
