/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.BernsteinVazirani.Endpoint.Execution
public import QuantumAlg.Primitives.WalshHadamard.Readout.Size
import all QuantumAlg.Algorithms.BernsteinVazirani.Endpoint.Execution
import all QuantumAlg.Primitives.WalshHadamard.Readout.Size

/-! # Static size of the complete BernsteinVazirani program -/

namespace QuantumAlg.BernsteinVazirani

/-- The budget includes the shared Walsh execution's complete native syntax. -/
@[expose] public def codeSizeLimit (n : Nat) : Nat := WalshHadamard.Readout.codeSizeLimit n

/-- The fixed entrance uses the very same Walsh query, preparation, and packed readout. -/
public lemma algorithm_run_size_le (n : Nat) : (algorithm n).run.code.size ≤ codeSizeLimit n := by
  change (WalshHadamard.Readout.run n).code.size ≤ WalshHadamard.Readout.codeSizeLimit n
  exact (WalshHadamard.Readout.run_code_size n).le

end QuantumAlg.BernsteinVazirani
