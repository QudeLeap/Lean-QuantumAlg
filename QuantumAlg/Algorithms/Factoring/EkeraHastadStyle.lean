/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.KeyGeneration.Specification
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Context
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
public import QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Contract

import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.EventSyntax
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.EndpointPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.ScalarBudget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Prefix
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.DrawPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.QuadraticPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Time
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space.Literal
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space.Coordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.QuantumTime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration

/-!
# Ekerå–Håstad factoring with the original declared oracle

The modulus is a borrowed runtime word. One original-width bank serves all
sixteen observations of each actual batch and is reset before its next use.
The executable reads the original borrowed modulus for sampling, modular
query-operand preparation, and recovery. The witness certifies the original
source oracle and success law. The complete run preserves the caller and its
external reference, and its retained optional factor and zero bank satisfy
the original state requirements.

The reduction is [EH17, source.tex:878-966]. The short-DLP state, measurements,
and lattice recovery are [E23, arxiv-v5.tex:218-299,329-355].
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle

open Canonical Canonical.OracleModel
open Native.Declared.Retry

noncomputable section

/-- Ekerå–Håstad factoring with a borrowed modulus and declared oracle.

**Input.**
- A borrowed modulus $N>1$, a real target $0<\eta<1$ and the declared
  short discrete logarithm oracle interpreted for that modulus.
**Output.**
- An optional checked nontrivial divisor of $N$. The algorithm resets the
  reused bank and preserves the borrowed word jointly with the reference.
**Resource budget.**
- The algorithm runs $k=\lceil\log(\eta/2)/\log(147/256)\rceil$ batches of
  sixteen samples on one bank, using at most $16k$ queries.
- The bounds cover preparation, query operands, gates, measurements, resets,
  classical recovery and selection, both storage roles, quantum time and
  the size of the stored circuit.
**Success.**
- If one source batch fails with probability $f$, success is at least $1-f^k$.
  The separate ordered-key theorem gives at least $1-\eta$ on average for
  sufficiently large prime widths.
**Source.**
- [EH17, source.tex:878-966] gives the factoring reduction.
  [E23, arxiv-v5.tex:218-299,329-355] describes sampling and lattice recovery.
-/
public def problem (N : Nat) (η : Real) (_etaPositive : 0 < η) (_etaLessOne : η < 1) :
    let q := Nat.clog 2 N
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    let execution := ExecutionModel.quantum AlgorithmGate.model
      (ShortDLP.declaredModelWithWidths N m ell q) BitWord.model .empty
    let empty : RuntimeCtx .quantum := .empty
    let caller := empty.addBorrowedInput empty.canonicalFreshKey
      (.unsignedWord (Nat.clog 2 (N + 1) + 1)) (by decide)
    let count := NativeFiniteRetry.Calibration.retryCount η
    Problem execution caller (Finite.context caller (by rfl) N count)
      (LatticeBatchRecoveryOutput.OutputShape N) where
  Witness := PLift (Input N)
  valid := fun environment witness _ => environment = Native.Declared.sourceEnvironment witness.down
  initialization := fun _ _ state =>
    NativeFiniteRetry.Calibration.retryCount η ≠ 0 →
      Native.Declared.StoredOperands.admitsModulus .empty N state
  accepts := fun _ _ _ output => output ∈ Finite.AllKeys.accepts N
  successLB := fun _ witness =>
    ⟨1 - Finite.AllKeys.sourceFailure witness.down ^
      NativeFiniteRetry.Calibration.retryCount η, tsub_le_self⟩
  states := fun _ _ =>
    [Finite.Cleanup.stateRequirement
      (Native.Declared.StoredOperands.borrowedContext .empty N)
      (Native.Declared.StoredOperands.borrowedContext_empty .empty rfl N) N
      (NativeFiniteRetry.Calibration.retryCount η)]
  resources :=
    let count := Nat.ceil (Real.log (η / 2) / Real.log ((147 : Real) / 256))
    { events := literalEhField% events N count
      resident := literalEhField% resident N count
      auxiliary := literalEhField% auxiliary N count
      codeSize := literalEhField% codeSize N count }
  quantumTimeLimit :=
    let count := Nat.ceil (Real.log (η / 2) / Real.log ((147 : Real) / 256))
    literalEhField% time N count

private lemma calibratedCount_eq_literal (η : Real) :
    NativeFiniteRetry.Calibration.retryCount η =
      Nat.ceil (Real.log (η / 2) / Real.log ((147 : Real) / 256)) := rfl

open Native.Declared.StoredOperands in
private lemma borrowedResident_eq_literal (N count : Nat) :
    (borrowedProblem .empty rfl N count).resources.resident = literalEhSpace N count true := by
  change _ + _ = _
  rw [residentSpace_eq_counts, qubitBound_eq_arithmetic, classicalBitBound_eq_arithmetic]
  all_goals rfl

open Native.Declared.StoredOperands in
private lemma borrowedAuxiliary_eq_literal (N count : Nat) :
    (borrowedProblem .empty rfl N count).resources.auxiliary = literalEhSpace N count false := by
  change _ + _ = _
  rw [auxiliarySpace_eq_counts, qubitBound_eq_arithmetic, classicalBitBound_eq_arithmetic]
  all_goals rfl

open Native.Declared.StoredOperands in
private lemma solves_literal (N : Nat) (η : Real) (positive : 0 < η) (small : η < 1) :
    Algorithm.Solves
      (borrowedAlgorithm .empty rfl N (NativeFiniteRetry.Calibration.retryCount η))
      (problem N η positive small) := by
  let count := NativeFiniteRetry.Calibration.retryCount η
  have previous := borrowedAlgorithm_solves .empty rfl N count
  have calibration := calibratedCount_eq_literal η
  refine
    { success := previous.success
      states := previous.states
      borrowed := previous.borrowed
      events := ?_
      resident := ?_
      auxiliary := ?_
      time := ?_
      codeSize := ?_ }
  · intro environment witness reference input valid initialized path supported
    have current := previous.events environment witness reference input valid initialized
      path supported
    exact current.trans_eq ((completedEventBudget_eq_literal N count).trans
      ((congrArg (literalEndpointEvents N) calibration).trans rfl))
  · intro environment witness reference input valid initialized path supported
    have current := previous.resident environment witness reference input valid initialized
      path supported
    exact current.trans_eq ((borrowedResident_eq_literal N count).trans
      ((congrArg (fun n => literalEhSpace N n true) calibration).trans rfl))
  · intro environment witness reference input valid initialized path supported
    have current := previous.auxiliary environment witness reference input valid initialized
      path supported
    exact current.trans_eq ((borrowedAuxiliary_eq_literal N count).trans
      ((congrArg (fun n => literalEhSpace N n false) calibration).trans rfl))
  · intro environment witness reference input valid initialized path supported
    have current := previous.time environment witness reference input valid initialized
      path supported
    have original : completedQuantumTimeLimit N count = literalEhTime N count :=
      completedQuantumTimeLimit_eq_arithmetic N count
    exact current.trans_eq (original.trans ((congrArg (literalEhTime N) calibration).trans rfl))
  · have original : completedSizeLimit N count = literalEhSize N count :=
      completedSizeLimit_eq_arithmetic N count
    exact previous.codeSize.trans_eq
      (original.trans ((congrArg (literalEhSize N) calibration).trans rfl))

/-- The complete borrowed-modulus run solves the original calibrated source problem. -/
@[entrypoint precision:=[η]]
public theorem main (N : Nat) (η : Real) (etaPositive : 0 < η) (etaLessOne : η < 1) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
      (problem N η etaPositive etaLessOne) :=
  ⟨Native.Declared.StoredOperands.borrowedAlgorithm .empty rfl N
      (NativeFiniteRetry.Calibration.retryCount η),
    solves_literal N η etaPositive etaLessOne⟩

end

end QuantumAlg.Factoring.EkeraHastadStyle
