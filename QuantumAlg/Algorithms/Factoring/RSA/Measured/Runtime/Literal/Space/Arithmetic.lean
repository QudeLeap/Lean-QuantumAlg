/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Inverse
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Arithmetic

/-! # Scalar arithmetic of the actual two role-specific RSA space budgets -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open RSA2048.Measured.Runtime

noncomputable section

private def literalLiveArithmetic (q w measured additionalMembers count : Nat) : Nat :=
  let perRound := Nat.add (Nat.add (Nat.mul 19 q)
    (Nat.mul (Nat.add additionalMembers 2) measured)) 2
  let frame := Nat.succ (Nat.add (Nat.mul count perRound) q)
  let operands := Nat.succ (Nat.mul 4 w)
  Nat.add (Nat.add frame operands) (Nat.add measured (Nat.sub w 2))

private def literalScratchArithmetic (q w first ell wide : Nat) : Nat :=
  let recovery := LatticeBatchRecoveryWorkspace.literalAllocationBits q first ell wide
  let power := Nat.add (Nat.mul 8 q) 2
  scalarScratch q w (roundScratchBits w (Nat.add w 3)) (Nat.add recovery power)

/-- All live caller-independent cache, measurement, recovery and result cells. -/
def literalAddedArithmetic (N additionalMembers count : Nat) : Nat :=
  let q := Nat.clog 2 N
  let w := Nat.clog 2 (Nat.succ N)
  let m := Nat.succ (Nat.div q 2)
  let ell := Nat.div (Nat.succ m) 2
  let first := Nat.add ell m
  let measured := Nat.add first ell
  let scale := Nat.pow 2 20
  let widthBase := Nat.succ (Nat.add (Nat.add (Nat.size N) ell) m)
  let wide := Nat.add (Nat.mul 2 (Nat.mul scale widthBase)) 2
  if count = 0 then Nat.succ q
  else Nat.add (literalLiveArithmetic q w measured additionalMembers count)
    (literalScratchArithmetic q w first ell wide)

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

private lemma literalAddedBits_eq_arithmetic (N count : Nat) :
    literalAddedBits N count = literalAddedArithmetic N Configuration.additionalMembers count := by
  unfold literalAddedBits literalAddedArithmetic literalLiveBits literalScratchBits
    literalRecoveryScratchBits literalLiveArithmetic literalScratchArithmetic
  rw [signedWidth_eq_literal, LatticeBatchRecoveryWorkspace.allocationBits_eq_literal]
  rfl

omit configuration in
private def literalQubitArithmetic (N count : Nat) : Nat :=
  if count = 0 then 0 else Nat.add (Nat.mul 2 (Nat.clog 2 (Nat.succ N))) 4

omit configuration in
/-- Model-independent role-specific allowance for the canonical actual borrowed caller. -/
def literalCanonicalSpace (N additionalMembers count : Nat) (resident : Bool) :
    SpacePool .quantum :=
  let w := Nat.clog 2 (Nat.succ N)
  let added := literalAddedArithmetic N additionalMembers count
  let classical := if resident then Nat.add (Nat.succ w) added else added
  SpacePool.ofCounts
    [(.classicalBits, classical), (.quantumSystems 2, literalQubitArithmetic N count)]

lemma canonical_auxiliary_eq_arithmetic (N count : Nat) :
    (borrowedContext (.empty : RuntimeCtx .quantum) N).auxiliarySpace + runtimeSpaceLimit N count =
      literalCanonicalSpace N Configuration.additionalMembers count false := by
  rw [canonical_auxiliary_lit, literalAddedBits_eq_arithmetic]
  rfl

lemma canonical_resident_eq_arithmetic (N count : Nat) :
    (borrowedContext (.empty : RuntimeCtx .quantum) N).residentSpace + runtimeSpaceLimit N count =
      literalCanonicalSpace N Configuration.additionalMembers count true := by
  rw [canonical_resident_lit, literalAddedBits_eq_arithmetic]
  rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
