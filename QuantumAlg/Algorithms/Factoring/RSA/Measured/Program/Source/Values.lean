/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Store
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Indexed
import all QuantumAlg.Core.Execution.Store.Read

/-!
# The original native RSA source values and Store update
-/

namespace QuantumAlg.Factoring.RSA.Measured.Program

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- Mathematical observation of the actual native source cell in its original bit convention. -/
def sourceStoredSample {ctx : RuntimeCtx .quantum} {N : Nat}
    (sample : CInputRef ctx (.bits (residueSamplingBits N))) (stored : Store ctx) :
    Fin (2 ^ residueSamplingBits N) :=
  BitWord.Random.sampleEquiv (residueSamplingBits N) (stored.read sample)

variable [configuration : Configuration]
  (N : Nat) {ctx : RuntimeCtx .quantum}
  (sample : CWriteRef ctx (.bits (residueSamplingBits N)))
  (parameter : CWriteRef ctx (ParameterShape N))

/-- Complete caller store after the actual source draw and actual parameter computation. -/
def sourceStore (before : Store ctx) (value : Fin (2 ^ residueSamplingBits N)) : Store ctx :=
  (ShorStyle.Canonical.Sampler.Program.step
    (model := MeasuredRSAModel) N (FirstAccepted.cellRead sample) parameter
    (before.write sample (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value)))).1

omit configuration in
/-- The actual scoped computation writes the parameter of that identical native random draw. -/
lemma rsaMeasuredParent_sourceStore_value (input : Input N) (before : Store ctx)
    (value : Fin (2 ^ residueSamplingBits N)) :
    sourceStore N sample parameter before value =
      (before.write sample
        (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value))).write parameter
          (parameterValue input value) := by
  exact ShorStyle.Canonical.Sampler.Program.samplerProgram_store
    (model := MeasuredRSAModel) input.samplerInput
    (FirstAccepted.cellRead sample) parameter
    (before.write sample (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value))) value
    (show (before.write sample
      (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value))).read
        (FirstAccepted.cellRead sample) = _ from Store.read_write_same before sample _)

omit configuration in
/-- The complete stored parameter is the one computed from the source actually drawn. -/
lemma rsaMeasuredParent_sourceStore_parameter (input : Input N) (before : Store ctx)
    (value : Fin (2 ^ residueSamplingBits N)) :
    (sourceStore N sample parameter before value).read (FirstAccepted.cellRead parameter) =
      parameterValue input value :=
  (congrArg (fun store : Store ctx => store.read (FirstAccepted.cellRead parameter))
    (rsaMeasuredParent_sourceStore_value N sample parameter input before value)).trans
      (Store.read_write_same _ parameter _)

omit configuration in
/-- A distinct parameter destination preserves the source bits of the same actual draw. -/
lemma rsaMeasuredParent_sourceStore_sample (input : Input N) (before : Store ctx)
    (value : Fin (2 ^ residueSamplingBits N)) (separate : parameter.key ≠ sample.key) :
    (sourceStore N sample parameter before value).read (FirstAccepted.cellRead sample) =
      .bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value) :=
  (congrArg (fun store : Store ctx => store.read (FirstAccepted.cellRead sample))
    (rsaMeasuredParent_sourceStore_value N sample parameter input before value)).trans
      ((Store.read_write_other _ parameter sample.toCStorageRef _ separate).trans
        (Store.read_write_same before sample _))

end

end QuantumAlg.Factoring.RSA.Measured.Program
