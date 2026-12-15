/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.Seed
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.Seed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Model
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Seed.Blocks

/-!
# Actual fresh sampling and sixteen more rounds on the same bank

One new source draw and its complete parameter computation precede sixteen
actual member/measurement/packing/reset/reload rounds. The caller supplies
the existing bank and measurement cells. The code preserves and restores
the internal complete-store seed invariant needed for subsequent batches.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse

noncomputable section

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment}

open Execution ShortDLP.CompiledMAU

variable (base : RuntimeCtx .quantum) (N : Nat)
  (sameWires : base.quantumWires =
    (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)
  (originalCells : Fin (measurementBits N) → CWriteRef base (.finite 2))

/-- The stored new parameter selects sixteen complete rounds on the existing physical bank. -/
def rounds : Circuit RuntimeRound.model (sampledContext base N) (context base N) :=
  ProductDispatch.Repetition.rounds N base sameWires originalCells

/-- Fresh actual sampling feeds the same bank, with no quantum allocation in this continuation. -/
def code : Circuit RuntimeRound.model base (context base N) :=
  ProductDispatch.Repetition.code N base sameWires originalCells

/-- Complete output lists the original bank and cells plus all newly retained source results. -/
def run : AlgorithmRun RuntimeRound.model base (context base N) (NativeBatch.resultShape N) where
  code := code base N sameWires originalCells
  output := Output.all (context base N)
    (.read (.product (finalSample base N)
      (.product (finalParameter base N) (finalResults base N))))

/-- Every surviving original and new entry appears in the actual output manifest. -/
lemma nativeBatchReuse_output_listing :
    (run base N sameWires originalCells).output.listing = (context base N).keys := rfl

/-- The complete actual continuation restores the same seed in every complete store block. -/
lemma nativeBatchReuse_code_seedBlocks (input : Input N)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (RuntimeRound.model.HiddenState × History))
    (seeded : RuntimeRound.HasSeedBlocks
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N) sameWires N state) :
    RuntimeRound.HasSeedBlocks (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (nativeBatchReuse_context_wires base N sameWires) N
      ((code base N sameWires originalCells).execute environment Reference state) := by
  exact ProductDispatch.Repetition.code_seeded input base sameWires originalCells
    environment state seeded

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse
