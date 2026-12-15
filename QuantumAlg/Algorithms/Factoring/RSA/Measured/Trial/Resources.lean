/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds

/-! # Independent path budgets for paid RSA member operand preparation -/

namespace QuantumAlg.Factoring.RSA.Measured.Trial

open Execution EkeraHastadStyle.Canonical
open ClassicalRoutines.Modular.NativePower
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable {ctx : RuntimeCtx .quantum} {N : Nat}
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N)

/-- Actual base conversion and computation of the public half exponent at extended width. -/
def setupPrefixTrace (N : Nat) : List (Resource.Event Model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := Model)
      (.wordResize (modulusBits N) (arithmeticBits N))),
    .classicalOperation (BitWord.selectedCoordinate (execution := Model)
      (.residueEncoding .pack (arithmeticBits N))),
    .classicalOperation (BitWord.selectedCoordinate (execution := Model)
      (.wordUnary .decrement (arithmeticBits N + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := Model)
      (.wordUnary .shiftRight (arithmeticBits N + 1)))]

/-- The same actual setup executes four instructions followed by the native runtime power. -/
lemma setup_eventTrace (path : (setup modulus parameter cells).Path) :
    (setup modulus parameter cells).eventTrace path = setupPrefixTrace N ++
      (Runtime.into (model := Model) modulus (readCell cells.encodedGenerator)
        (readCell cells.exponent) cells.target).eventTrace path.2.2.2.2 := by
  simp only [setup, Target.code, Circuit.eventTrace, BitWord.bitWord_instruction_eventTrace,
    Target.resizedBase, Target.canonicalBase, Target.subtractOne, Target.halveExponent,
    setupPrefixTrace]
  rfl

/-- Independent event budget for the real paid operand setup. -/
def setupEnvelope (N : Nat) : ResourcePool Model :=
  ResourcePool.ofList (setupPrefixTrace N) +
    Runtime.eventEnvelope Model (arithmeticBits N) (arithmeticBits N + 1)

lemma setup_pool_le (path : (setup modulus parameter cells).Path) :
    (setup modulus parameter cells).resourcePool path ≤ setupEnvelope N := by
  rw [Circuit.resourcePool, setup_eventTrace, ResourcePool.ofList_append, setupEnvelope]
  apply add_le_add le_rfl
  change (Runtime.into (model := Model) modulus (readCell cells.encodedGenerator)
    (readCell cells.exponent) cells.target).resourcePool path.2.2.2.2 ≤ _
  exact Runtime.into_pool_le (model := Model) modulus (readCell cells.encodedGenerator)
    (readCell cells.exponent) cells.target path.2.2.2.2

lemma setup_unitDepth_le (path : (setup modulus parameter cells).Path) :
    (setup modulus parameter cells).depth (fun _ => 1) path ≤
      8 + 6 * (arithmeticBits N + 1) := by
  let code := Runtime.into (model := Model) modulus (readCell cells.encodedGenerator)
    (readCell cells.exponent) cells.target
  have power : code.depth (fun _ => 1) path.2.2.2.2 ≤ 4 + 6 * (arithmeticBits N + 1) :=
    Runtime.into_unitDepth_le (model := Model) modulus (readCell cells.encodedGenerator)
      (readCell cells.exponent) cells.target path.2.2.2.2
  change 1 + (1 + (1 + (1 + code.depth (fun _ => 1) path.2.2.2.2))) ≤ _
  omega

lemma setup_resident_le (path : (setup modulus parameter cells).Path) :
    (setup modulus parameter cells).peakResidentSpace path ≤
      ctx.residentSpace + powerSpace .quantum (arithmeticBits N) := by
  let code := Runtime.into (model := Model) modulus (readCell cells.encodedGenerator)
    (readCell cells.exponent) cells.target
  have power : code.peakResidentSpace path.2.2.2.2 ≤
      ctx.residentSpace + powerSpace .quantum (arithmeticBits N) :=
    Runtime.into_resident_le (model := Model) modulus (readCell cells.encodedGenerator)
      (readCell cells.exponent) cells.target path.2.2.2.2
  let visited : List (RuntimeCtx .quantum) := code.visitedContexts path.2.2.2.2
  change Circuit.peak RuntimeCtx.residentSpace ([ctx, ctx, ctx, ctx] ++ visited) ≤ _
  rw [Circuit.peak_append]
  have prefixPeak : Circuit.peak RuntimeCtx.residentSpace [ctx, ctx, ctx, ctx] =
      ctx.residentSpace := by
    simp only [Circuit.peak, List.foldr_cons, List.foldr_nil,
      SpacePool.max_zero, SpacePool.max_self]
  rw [prefixPeak]
  exact SpacePool.max_le (le_add_of_nonneg_right zero_le) power

lemma setup_auxiliary_le (path : (setup modulus parameter cells).Path) :
    (setup modulus parameter cells).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + powerSpace .quantum (arithmeticBits N) := by
  let code := Runtime.into (model := Model) modulus (readCell cells.encodedGenerator)
    (readCell cells.exponent) cells.target
  have power : code.peakAuxiliarySpace path.2.2.2.2 ≤
      ctx.auxiliarySpace + powerSpace .quantum (arithmeticBits N) :=
    Runtime.into_auxiliary_le (model := Model) modulus (readCell cells.encodedGenerator)
      (readCell cells.exponent) cells.target path.2.2.2.2
  let visited : List (RuntimeCtx .quantum) := code.visitedContexts path.2.2.2.2
  change Circuit.peak RuntimeCtx.auxiliarySpace ([ctx, ctx, ctx, ctx] ++ visited) ≤ _
  rw [Circuit.peak_append]
  have prefixPeak : Circuit.peak RuntimeCtx.auxiliarySpace [ctx, ctx, ctx, ctx] =
      ctx.auxiliarySpace := by
    simp only [Circuit.peak, List.foldr_cons, List.foldr_nil,
      SpacePool.max_zero, SpacePool.max_self]
  rw [prefixPeak]
  exact SpacePool.max_le (le_add_of_nonneg_right zero_le) power

end

end QuantumAlg.Factoring.RSA.Measured.Trial
