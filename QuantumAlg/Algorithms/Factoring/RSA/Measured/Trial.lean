/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.Target.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial.Setup
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-!
# Actual input wiring for one paid RSA trial

The original sampled parameter supplies the generator. The actual
stored modulus supplies the paid target exponent and the runtime
modular power that computes the target. The public index determines
the original precision and terminal shape [EH17, source.tex:878-966].
-/

namespace QuantumAlg.Factoring.RSA.Measured.Trial

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured

variable {ctx : RuntimeCtx .quantum} {N : Nat}

variable (noQuantum : ctx.quantumWires = [])

private abbrev trialRun (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (cells : Cells ctx N) (result : CWriteRef ctx (.bits (measurementBits N))) :=
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.run ctx noQuantum
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (readCell cells.generator)
    (readCell cells.target) modulus result

/-- One original-precision actual trial initialized from the caller's real sampled parameter. -/
def run (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N)
    (result : CWriteRef ctx (.bits (measurementBits N))) :
    AlgorithmRun Model ctx
      (context ctx noQuantum (shortLogBits N) (tradeoffBits N) (arithmeticBits N))
      (.bits (measurementBits N)) :=
  ⟨(setup modulus parameter cells).seq (trialRun noQuantum modulus cells result).code,
    (trialRun noQuantum modulus cells result).output⟩

end

end QuantumAlg.Factoring.RSA.Measured.Trial
