/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Model
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord

/-! # Execution model for a measured short-DLP round with native word operations -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

noncomputable section

/-- Concrete arithmetic and native bit/word processing, with no oracle service. -/
public abbrev model : ExecutionModel := .quantum AlgorithmGate.model .empty BitWord.model

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
