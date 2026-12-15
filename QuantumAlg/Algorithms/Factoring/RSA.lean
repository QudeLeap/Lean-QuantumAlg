/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.Configuration
public import QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Core.Algorithm.Solves
import QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.EventSyntax

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space.Arithmetic
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Time
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration

/-!
# RSA factoring with one recycled control qubit

The actual program reads one borrowed modulus word for sampling, member
arithmetic and lattice recovery. The original good-key witness specifies
the required factor and probability. Each measured member preserves the
original precision, resets the reusable bank and retains its paid output.
Classical storage and operations and the size of the complete stored program
are included alongside physical gates and time.

The conditional good-key success is at least `1 - η/2`. The separate
ordered-key result charges the exceptional-key loss once and proves success
at least `1 - η` eventually in the original prime width. Inputs may retain
arbitrary external-reference correlations. The independent state and borrowed
restoration clauses observe those correlations on the same execution.

The reduction is [EH17, source.tex:878-966]. Quantum sampling and lattice
recovery are [E23, arxiv-v5.tex:218-299,329-355]. The measured Fourier identity
is [GN96, 9511007.tex:100-114,246-266]. The actual measured arithmetic uses the
construction in [G25, main.tex:199-295,354-360].
-/

namespace QuantumAlg.Factoring.RSA

open Execution EkeraHastadStyle.Canonical
open Measured.Runtime

noncomputable section

/-- Measured RSA factoring with a recycled control qubit.

**Input.**
- A borrowed modulus $N=pq$ and a real target $0<\eta<1$. The good-key
  witness certifies the prime widths and the bound on $\gcd(p-1,q-1)$.
  The factors are unknown to the algorithm.
**Output.**
- An optional checked factor. Each output restores the prepared bank.
  The borrowed word retains its joint state with the external reference.
**Resource budget.**
- Each of $k=\lceil\log(\eta/2)/\log(147/256)\rceil$ batches uses two
  required samples and $a\ge14$ additional samples on the same bank.
- The bounds cover native gates, measurements, resets, quantum time,
  classical sampling, arithmetic, recovery and selection, resident and
  auxiliary space, and all branches of the stored circuit.
**Success.**
- The probability of returning $p$ or $q$ is at least $1-\eta/2$ for a good
  key. The separate ordered-key theorem gives at least $1-\eta$ on average
  for sufficiently large prime widths.
**Source.**
- [EH17, source.tex:878-966] and [E23, arxiv-v5.tex:218-299,329-355] give
  the reduction, sampling and recovery.
- [GN96, 9511007.tex:100-114,246-266] and [G25, main.tex:199-295,354-360]
  supply the measured Fourier and arithmetic constructions.
-/
public def problem (N additionalMembers : Nat) (members : 14 ≤ additionalMembers)
    (η : Real) (_positive : 0 < η) (_small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    let empty : RuntimeCtx .quantum := .empty
    let caller := empty.addBorrowedInput empty.canonicalFreshKey
      (.unsignedWord (Nat.clog 2 (N + 1) + 1)) (by decide)
    Problem (.quantum AlgorithmGate.model .empty BitWord.model .empty) caller
      (outputContext caller (by rfl) N (NativeFiniteRetry.Calibration.retryCount η))
      (LatticeBatchRecoveryOutput.OutputShape N) := by
  letI : Configuration := ⟨additionalMembers, members⟩
  let caller := borrowedContext (.empty : RuntimeCtx .quantum) N
  let empty := borrowedContext_empty (.empty : RuntimeCtx .quantum) rfl N
  let count := Nat.ceil (Real.log (η / 2) / Real.log ((147 : Real) / 256))
  exact
    { Witness := GoodKeyModel N
      valid := fun _ _ _ => True
      initialization := fun _ _ state => NativeFiniteRetry.Calibration.retryCount η ≠ 0 →
        admitsBorrowedModulus .empty N state
      accepts := fun _ key _ output => NativeRetrySelection.decodeFactor output ∈
        NativeBatchSuccess.accepts key
      successLB := fun _ _ => ⟨1 - ENNReal.ofReal (η / 2), tsub_le_self⟩
      states := fun _ _ =>
        [stateRequirement caller empty N (NativeFiniteRetry.Calibration.retryCount η)]
      resources :=
        { events := literalRsaField% events N additionalMembers count
          resident := literalRsaField% resident N additionalMembers count
          auxiliary := literalRsaField% auxiliary N additionalMembers count
          codeSize := literalRsaField% codeSize N additionalMembers count }
      quantumTimeLimit := literalRsaField% time N additionalMembers count }

private lemma calibratedCount_eq_literal (η : Real) :
    NativeFiniteRetry.Calibration.retryCount η =
      Nat.ceil (Real.log (η / 2) / Real.log ((147 : Real) / 256)) := rfl

private lemma solves_literal (N additionalMembers : Nat) (members : 14 ≤ additionalMembers)
    (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    Algorithm.Solves (storedAlgorithm .empty rfl N (NativeFiniteRetry.Calibration.retryCount η))
      (problem N additionalMembers members η positive small) := by
  let : Configuration := ⟨additionalMembers, members⟩
  let count := NativeFiniteRetry.Calibration.retryCount η
  have prior := storedRealAlgorithm_solves .empty rfl N η positive small
  have calibrated := calibratedCount_eq_literal η
  refine
    { success := prior.success
      states := prior.states
      borrowed := prior.borrowed
      events := ?_
      resident := ?_
      auxiliary := ?_
      time := ?_
      codeSize := ?_ }
  · intro environment key reference input valid initialized path supported
    have keyWidth : 5 ≤ arithmeticBits N := key_wide N key
    have wide : 0 < arithmeticBits N := by omega
    have current := prior.events environment key reference input valid initialized path supported
    exact current.trans_eq ((runEventBudget_eq_literal N count wide).trans
      ((congrArg (literalRunEvents N additionalMembers) calibrated).trans rfl))
  · intro environment key reference input valid initialized path supported
    have current := prior.resident environment key reference input valid initialized path supported
    exact current.trans_eq ((canonical_resident_eq_arithmetic N count).trans
      ((congrArg (fun n => literalCanonicalSpace N additionalMembers n true) calibrated).trans rfl))
  · intro environment key reference input valid initialized path supported
    have current := prior.auxiliary environment key reference input valid initialized path supported
    exact current.trans_eq ((canonical_auxiliary_eq_arithmetic N count).trans
      ((congrArg (fun n => literalCanonicalSpace N additionalMembers n false)
        calibrated).trans rfl))
  · intro environment key reference input valid initialized path supported
    have current := prior.time environment key reference input valid initialized path supported
    exact current.trans_eq ((operativeTime_eq_literal N count).trans
      ((congrArg (literalQuantumTime N additionalMembers) calibrated).trans rfl))
  · exact prior.codeSize.trans_eq ((codeSizeLimit_eq_literalSyntax N count).trans
      ((congrArg (literalSyntaxBudget N additionalMembers) calibrated).trans rfl))

/-- The actual borrowed-modulus program meets the full calibrated RSA problem. -/
@[entrypoint precision:=[η]]
public theorem main (N additionalMembers : Nat) (members : 14 ≤ additionalMembers)
    (η : Real) (positive : 0 < η) (small : η < 1) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
      (problem N additionalMembers members η positive small) := by
  let : Configuration := ⟨additionalMembers, members⟩
  exact ⟨storedAlgorithm .empty rfl N (NativeFiniteRetry.Calibration.retryCount η),
    solves_literal N additionalMembers members η positive small⟩

end

end QuantumAlg.Factoring.RSA
