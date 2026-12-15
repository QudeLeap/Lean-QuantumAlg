/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Cells
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Caller
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Frame
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-!
# The original complete batch from actual borrowed storage

The original retained draw, parameter, sixteen samples and factor cells are
unchanged. The source and every declared query use the same borrowed modulus. The original
quantum bank is allocated once.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev retainedModulus : CInputRef (Batch.sourceContext base N)
    (.unsignedWord (arithmeticBits N + 1)) :=
  ShorStyle.Canonical.Sampler.Retained.liftInput (N := N) modulus

private abbrev storageModulus : CInputRef (Batch.storageContext base N)
    (.unsignedWord (arithmeticBits N + 1)) :=
  Batch.fixedInput base N (retainedModulus base N modulus)

private abbrev bankModulus : CInputRef (Batch.context base noQuantum N)
    (.unsignedWord (arithmeticBits N + 1)) :=
  Batch.callerInput base noQuantum N modulus

/-- The actual first paid source uses the original two retained storage entries. -/
def batchSource : Circuit (model N) base (Batch.sourceContext base N) :=
  .seq (ShorStyle.Canonical.Sampler.Retained.allocation (model := model N) base N)
    (StoredSource.draw (paidOracle N) N (retainedModulus base N modulus)
      (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
      (ShorStyle.Canonical.Sampler.Retained.sampleRef base N))

/-- The only quantum bank and its measured cells follow the original source and terminal storage. -/
def batchSetup : Circuit (model N) base (Batch.context base noQuantum N) :=
  .seq (batchSource base N modulus)
    (.seq (Native.Batch.Slots.allocate (model := model N) (Batch.sourceContext base N) N)
      (.seq (prepare (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N)
        (allocate (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N)))

/-- A fresh draw overwrites the same source and parameter entries on the existing bank. -/
def batchRedraw : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  StoredSource.draw (paidOracle N) N (bankModulus base noQuantum N modulus)
    (Batch.parameterRef base noQuantum N) (Batch.sourceRef base noQuantum N)

/-- Save the later actual packed observation after the complete old-bank reset. -/
def batchReusedSample (index : Fin 16) :
    Circuit (model N) (Batch.context base noQuantum N) (Batch.context base noQuantum N) :=
  .seq (reusedCode (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N)) (Batch.copy base noQuantum N index)

/-- The already supplied physical zero is used directly for the first copied observation. -/
def batchFirstSample : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  .seq (sampleBody (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N)) (Batch.copy base noQuantum N 0)

/-- The first actual observation has the original zero-provided bank, followed by fifteen resets. -/
def initialObservations : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  .seq (batchFirstSample base noQuantum N modulus)
    (Circuit.forRange 15 fun index => batchReusedSample base noQuantum N modulus index.succ)

/-- Actual allocation and source preparation followed by all sixteen first observations. -/
def initialSampleBatch : Circuit (model N) base (Batch.context base noQuantum N) :=
  .seq (batchSetup base noQuantum N modulus) (initialObservations base noQuantum N modulus)

/-- The later batch uses the original sixteen physical slots in order. -/
def laterObservations : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  Circuit.forRange 16 (batchReusedSample base noQuantum N modulus)

/-- Actual later redraw followed by sixteen same-bank paid resets and observations. -/
def laterSampleBatch : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  .seq (batchRedraw base noQuantum N modulus)
    (laterObservations base noQuantum N modulus)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
