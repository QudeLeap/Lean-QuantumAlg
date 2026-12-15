/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.SourceLaw
import all QuantumAlg.Primitives.ShortDLP.BornProbability.Distribution

/-!
# Original conditional EH source weight

The source Born weight equals the selected mathematical short-discrete-logarithm
law at every stored parameter and measured exponent outcome.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- The original short-DLP source Born weight for one stored parameter value. -/
abbrev sourceWeight (N : Nat) (input : Input N)
    (value : (ParameterShape N).Value)
    (outcome : Fin (measurementBits N) → Bool) : ℂ :=
  (((ShortDLP.measurement (Native.parameters N)).outcomePMF
    (ShortDLP.BornProbability.evolvedState (Native.encoding input)
      (parameterUnit value) (parameterTarget value)) outcome).toReal : ℂ)

/-- The source Born weight is the original selected short-DLP law. -/
lemma sourceWeight_eq_selected {N : Nat} (input : Input N)
    (parameter : (ParameterShape N).Value)
    (outcome : Fin (measurementBits N) → Bool) :
    sourceWeight N input parameter outcome =
      ((selectedOutcomePMF parameter outcome).toReal : ℂ) := by
  exact congrArg (fun distribution : PMF (Fin (measurementBits N) → Bool) =>
    ((distribution outcome).toReal : ℂ))
    (Native.source_outcomePMF_eq_selected input parameter)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
