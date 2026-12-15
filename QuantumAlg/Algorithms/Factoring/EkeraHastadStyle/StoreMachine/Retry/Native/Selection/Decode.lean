/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
public import QuantumAlg.Core.Algorithm.ClassicalOp

/-! # Natural observation of a nominal optional factor word -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection

/-- Read the natural payload of the actual nominal optional word as a mathematical observation. -/
public def decodeFactor {N : Nat} : (LatticeBatchRecoveryOutput.OutputShape N).Value → Option Nat
  | .optionNone => none
  | .optionSome word => some word.toNat

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection
