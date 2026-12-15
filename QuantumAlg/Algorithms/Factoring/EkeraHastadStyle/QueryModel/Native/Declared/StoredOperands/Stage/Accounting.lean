/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Paid
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources

/-!
# Independent classical allowance for the paid original query operands

Each observation pays four explicit operand operations and the existing
native modular power. The one original group invocation has its original
event coordinate and is budgeted separately.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines

noncomputable section

/-- The actual resize, nominal residue pack, decrement, and shift at their native widths. -/
def setupPrefixEvents (N : Nat) : List (Resource.Event (model N)) :=
  [.classicalOperation (.wordResize (modulusBits N) (arithmeticBits N)),
    .classicalOperation (.residueEncoding .pack (arithmeticBits N)),
    .classicalOperation (.wordUnary .decrement (arithmeticBits N + 1)),
    .classicalOperation (.wordUnary .shiftRight (arithmeticBits N + 1))]

/-- Independent extra allowance for one original-width observation. -/
def setupEventBudget (N : Nat) : ResourcePool (model N) :=
  ResourcePool.ofList (setupPrefixEvents N) +
    Modular.NativePower.Runtime.eventEnvelope (model N) (arithmeticBits N) (arithmeticBits N + 1)

/-- The four instructions and modular power follow one another within the same actual stage. -/
def setupDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  ((setupPrefixEvents N).map duration).sum +
    Modular.NativePower.Runtime.depthBound (model := model N)
      (arithmeticBits N) (arithmeticBits N + 1) duration

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)

private abbrev power (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (cells : StoredTarget.Cells ctx N) : Circuit (model N) ctx ctx :=
  Modular.NativePower.Runtime.into (model := model N) modulus
    (.storage cells.encodedGenerator.toCStorageRef) (.storage cells.exponent.toCStorageRef)
    cells.target

/-- Every path of the actual paid preparation charges only its independent native allowance. -/
lemma paidSetup_resourcePool_le
    (path : (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).Path) :
    (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).resourcePool path ≤
      setupEventBudget N := by
  have native := Modular.NativePower.Runtime.into_pool_le (model := model N) modulus
    (.storage cells.encodedGenerator.toCStorageRef) (.storage cells.exponent.toCStorageRef)
    cells.target path.2.2.2.2
  change (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).resourcePool path ≤
    ResourcePool.ofList (setupPrefixEvents N) + _
  simp only [StoredTarget.setupForOracle, Modular.NativePower.Target.code, Circuit.resourcePool,
    Circuit.eventTrace, BitWord.bitWord_instruction_eventTrace,
    setupPrefixEvents, List.cons_append, List.nil_append]
  change ResourcePool.ofList (setupPrefixEvents N ++ (power modulus cells).eventTrace
    path.2.2.2.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add le_rfl native

/-- The actual paid preparation has the independent serial addition for arbitrary durations. -/
lemma paidSetup_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).Path) :
    (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).depth duration path ≤
      setupDuration N duration := by
  have native := Modular.NativePower.Runtime.into_depth_le (model := model N) modulus
    (.storage cells.encodedGenerator.toCStorageRef) (.storage cells.exponent.toCStorageRef)
    cells.target duration path.2.2.2.2
  change duration (.classicalOperation (.wordResize (modulusBits N) (arithmeticBits N))) +
    (duration (.classicalOperation (.residueEncoding .pack (arithmeticBits N))) +
      (duration (.classicalOperation (.wordUnary .decrement (arithmeticBits N + 1))) +
        (duration (.classicalOperation (.wordUnary .shiftRight (arithmeticBits N + 1))) +
          (power modulus cells).depth duration path.2.2.2.2))) ≤ _
  simp only [power, setupDuration, setupPrefixEvents, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
