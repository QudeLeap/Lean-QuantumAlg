/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout

/-!
# The ordinary runtime sum on the complete retained Window bank

This placement extends the actual padded query sum by the original address
and selector suffix. Its action keeps that entire suffix, the independent
modulus and both actual padding systems. It introduces no preparation,
measurement, lookup, query occurrence, or additional arithmetic operation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit

variable (w : Nat) (ports : PortAssignment)

/-- The existing native point sum beside the unchanged actual Window suffix. -/
def windowProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  (RuntimeBank.nativeView w).place
    (UnitaryCircuit.onBinaryPrefix (RuntimeBank.suffixEncoding w).width (program w ports))

/-- Complete action on every old Window coordinate and every independent workspace coordinate. -/
def windowStep (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  let next := step w ports (state.1, state.2.1)
  (next.1, (next.2, state.2.2))

/-- The actual whole-bank unitary has exact basis phases, with the entire old suffix retained. -/
lemma windowProgram_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w)
      (windowProgram w ports) environment (windowStep w ports) :=
  (RuntimeBank.nativeView w).place_realizes
    (UnitaryCircuit.Realizes.onBinaryPrefix (realizes w ports environment))

/-- Every original address and selector value remains unchanged, including high selector bits. -/
lemma windowStep_suffix (state : RuntimeBank.Prefix w) :
    (windowStep w ports state).2.2 = state.2.2 := rfl

/-- Actual E=false retains the full label, with arbitrary high payloads and workspace contents. -/
lemma windowStep_inactive (state : RuntimeBank.Prefix w)
    (disabled : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2.1 = false) :
    windowStep w ports state = state := by
  unfold windowStep
  rw [inactive_of_original w ports (state.1, state.2.1) disabled]

/-- The complete-bank program emits precisely the original controlled sum's elementary events. -/
lemma windowProgram_eventTrace : (windowProgram w ports).eventTrace =
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).eventTrace := by
  exact ((RuntimeBank.nativeView w).place_eventTrace _).trans
    ((UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventTrace _ _).trans (eventTrace w ports))

/-- Every native event is charged after the whole-bank physical placement. -/
lemma windowProgram_eventCost : (windowProgram w ports).eventCost =
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).eventCost := by
  have actual := congrArg
    (ResourcePool.ofList (model := .quantum AlgorithmGate.model .empty))
    (windowProgram_eventTrace w ports)
  simpa only [UnitaryCircuit.ofList_eventTrace_eq_eventCost] using actual

/-- Identity suffix placement leaves the actual native dependency duration unchanged. -/
lemma windowProgram_evaluatedEventDepth
    (duration : Resource.Event (.quantum AlgorithmGate.model .empty) → Nat) :
    (windowProgram w ports).evaluatedEventDepth duration =
      (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).evaluatedEventDepth
        duration := by
  exact ((RuntimeBank.nativeView w).place_evaluatedEventDepth _ duration).trans
    ((UnitaryCircuit.unitaryCircuit_onBinaryPrefix_evaluatedEventDepth _ _ _).trans
      (evaluatedEventDepth w ports duration))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
