/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.Configuration
public import QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
public import QuantumAlg.Core.Algorithm.Solves
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
import QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.EventSyntax

import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Size
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Peak

/-!
# Logical-resource estimate for single-control RSA-2048

The borrowed modulus is the only canonical caller data. The same program
executes four batches of twenty members and restores the retained caller and
reference. Original good-key witnesses certify the same conditional .99
guarantee. The independent space includes 4,100 quantum systems and the
actual classical operand and recovery workspace. The independent time
limit is 110,026,640,794,801, with physical gates, measurements and
native classical operations counted separately.

The fixed-size quantum and classical observations apply to the supported
paths for every admitted original exact-width key. The ordered-key result
separately proves the original average success. Both classical peaks fit
within 132 decimal GB on every syntactic path for the canonical caller.

The reduction is [EH17, source.tex:878-966], with sampling and postprocessing
from [E23, arxiv-v5.tex:218-299,329-355] and the measured Fourier reuse from
[GN96, 9511007.tex:100-114,246-266]. The actual measured arithmetic uses
[G25, main.tex:199-295,354-360].
-/

namespace QuantumAlg.Factoring.RSA2048

open Execution EkeraHastadStyle.Canonical
open RSA.Measured.Runtime Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

/-- Four batches of twenty samples for RSA-2048.

**Input.**
- A borrowed 2049-bit word holding a 2048-bit modulus. The good-key
  witness certifies two distinct 1024-bit primes and the required bound
  on the common divisor of their predecessors.
**Output.**
- An optional checked prime factor. Each output restores the prepared bank.
  The borrowed modulus and external reference are preserved jointly.
**Resource budget.**
- On supported paths the generic measured program uses at most 4,100 qubits
  and 110,026,640,794,801 units of quantum time. The event budget separately
  charges native gates, preparation, measurement and classical work.
- The limits are 1,053,148,168,835 resident and 1,053,148,166,786 auxiliary
  classical bits. The size bound covers the complete stored program.
**Success.**
- Success is at least $0.99$ on each good key. A separate theorem gives
  at least $0.99$ on average over the original ordered key distribution.
**Source.**
- [EH17, source.tex:878-966] and [E23, arxiv-v5.tex:218-299,329-355] give
  the reduction, sampling and recovery.
- [GN96, 9511007.tex:100-114,246-266] and [G25, main.tex:199-295,354-360]
  supply the measured Fourier and arithmetic constructions.
-/
public def problem (N : Nat) :
    let empty : RuntimeCtx .quantum := .empty
    let caller := empty.addBorrowedInput empty.canonicalFreshKey
      (.unsignedWord (Nat.clog 2 (N + 1) + 1)) (by decide)
    Problem (.quantum AlgorithmGate.model .empty BitWord.model .empty) caller
      (outputContext caller (by rfl) N 4) (LatticeBatchRecoveryOutput.OutputShape N) := by
  let caller := borrowedContext (.empty : RuntimeCtx .quantum) N
  let empty := borrowedContext_empty (.empty : RuntimeCtx .quantum) rfl N
  exact
    { Witness := NativeRSA2048.FixedKeyModel N
      valid := fun _ _ _ => True
      initialization := fun _ _ state => (4 : Nat) ≠ 0 → admitsBorrowedModulus .empty N state
      accepts := fun _ key _ output => NativeRetrySelection.decodeFactor output ∈
        NativeBatchSuccess.accepts key.val
      successLB := fun _ _ => ⟨ENNReal.ofReal ((99 : Real) / 100), by norm_num⟩
      states := fun _ _ => [stateRequirement caller empty N 4]
      resources :=
        { events := (literalRsaClassical% N 18 4) +
            ResourcePool.ofCounts
              (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
              [(.gate AlgorithmGate.Coordinate.toffoli, 19_254_517_596_160),
                (.gate AlgorithmGate.Coordinate.cnot, 74_265_936_855_040),
                (.gate AlgorithmGate.Coordinate.singleQubit, 16_506_186_343_601),
                (.measurement (2 : ℕ+), 2_750_117_806_640), (.preparation (2 : ℕ+), 4_100)]
          resident := SpacePool.ofCounts [(.classicalBits, 1_053_148_168_835),
            (.quantumSystems 2, 4_100)]
          auxiliary := SpacePool.ofCounts [(.classicalBits, 1_053_148_166_786),
            (.quantumSystems 2, 4_100)]
          codeSize := literalRsaField% codeSize N 18 4 }
      quantumTimeLimit := 110_026_640_794_801 }

private lemma solves_literal (N : Nat) :
    Algorithm.Solves (storedAlgorithm .empty rfl N 4) (problem N) := by
  have prior := storedFixedAlgorithm_solves .empty rfl N
  refine
    { success := ?_
      states := ?_
      borrowed := ?_
      events := ?_
      resident := ?_
      auxiliary := ?_
      time := ?_
      codeSize := ?_ }
  · intro environment key reference input valid initialized
    exact prior.success environment key reference input valid initialized
  · intro environment key reference input valid initialized requirement listed
    exact prior.states environment key reference input valid initialized requirement listed
  · intro environment key reference input valid initialized
    exact prior.borrowed environment key reference input valid initialized
  · intro environment key reference input valid initialized path supported
    have keyWidth : 5 ≤ arithmeticBits N := key_wide N key.val
    have wide : 0 < arithmeticBits N := by omega
    have current := prior.events environment key reference input valid initialized path supported
    exact current.trans_eq ((congrArg (fun bound => bound + quantumLedger)
      (runClassicalBudget_eq_literal N 4 wide)).trans rfl)
  · intro environment key reference input valid initialized path supported
    exact (prior.resident environment key reference input valid initialized path supported).trans_eq
      (canonical_resident_eq_literal key.widthModel)
  · intro environment key reference input valid initialized path supported
    have current := prior.auxiliary environment key reference input valid initialized path supported
    exact current.trans_eq (canonical_auxiliary_eq_literal key.widthModel)
  · intro environment key reference input valid initialized path supported
    exact prior.time environment key reference input valid initialized path supported
  · exact prior.codeSize.trans_eq ((codeSizeLimit_eq_literalSyntax N 4).trans rfl)

/-- The same actual four-batch algorithm solves the independent numerical RSA-2048 problem. -/
@[entrypoint]
public theorem main (N : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem N) :=
  ⟨storedAlgorithm .empty rfl N 4, solves_literal N⟩

end

end QuantumAlg.Factoring.RSA2048
