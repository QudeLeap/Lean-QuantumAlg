/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Shape
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source

/-! # Optional factor output of fixed-batch Ekerå–Håstad recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryOutput

noncomputable section

/-- Public optional factor shape produced by the fixed-batch recovery tail. -/
public abbrev OutputShape (N : Nat) : CShape := .option (.unsignedWord (modulusBits N))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryOutput
