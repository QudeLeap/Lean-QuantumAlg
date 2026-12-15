/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit.Depth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Budget
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Depth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Resources

/-! # Original native event and depth allowances of each actual literal round -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

variable {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx)

private abbrev dispatcher (operand : Parameter N ctx) :=
  Circuit.ProductFieldCases.code (width := modulusBits N) operand (arm N wires)

private lemma selected_pool_le (operand : Parameter N ctx)
    (path : (dispatcher N wires operand).Path) :
    (dispatcher N wires operand).resourcePool path ≤
      compiledCircuitEventEnvelopeInClassicalContext
        (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N BitWord.model .empty := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let chosen := Circuit.ProductFieldCases.paths operand (arm N wires) path
  let raw := ProductDispatch.withFirst N (Circuit.ProductTag.wordIndex chosen.1.first)
  let generator := parameterUnit raw
  let target := parameterTarget raw
  refine (Circuit.ProductFieldCases.path_accounting operand (arm N wires)
    (fun _ => 0) path).2.1.trans_le ?_
  change ResourcePool.ofList
    ((RuntimePlacement.memberProgram m ell width wires N generator target).eventTrace
      BitWord.model .empty) ≤ _
  rw [RuntimePlacement.shortDLP_runtimeMember_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost _ BitWord.model .empty]
  exact compiledCircuit_eventCost_le_classical_context m ell width N generator target
    BitWord.model .empty

private lemma selected_depth_le (operand : Parameter N ctx)
    (path : (dispatcher N wires operand).Path) :
    (dispatcher N wires operand).depth (fun _ => 1) path ≤
      compiledCircuitEventUnitDepth (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let chosen := Circuit.ProductFieldCases.paths operand (arm N wires) path
  let raw := ProductDispatch.withFirst N (Circuit.ProductTag.wordIndex chosen.1.first)
  let generator := parameterUnit raw
  let target := parameterTarget raw
  refine (Circuit.ProductFieldCases.path_accounting operand (arm N wires)
    (fun _ => 1) path).2.2.1.trans_le ?_
  change DepthExpr.depthEval (fun _ => 1)
    ((compiledCircuit m ell width N generator target).eventDepth BitWord.model .empty) ≤ _
  exact compiledCircuit_eventUnitDepth_classical_context_le m ell width N generator target
    BitWord.model .empty

/-- Literal selection and the measured suffix fit the original native event envelope. -/
lemma round_pool_le (operand : Parameter N ctx) (cells : Readouts N ctx)
    (result : Packed N ctx) (path : (round N wires operand cells result).Path) :
    (round N wires operand cells result).resourcePool path ≤
      RuntimeRound.eventEnvelope (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N :=
  RuntimeRound.Fixed.measuredSuffix_after_resourcePool_le
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wires N
    (dispatcher N wires operand) (selected_pool_le N wires operand) cells result path

/-- The actual literal member and its real measured suffix obey the original round depth bound. -/
lemma round_unitDepth_le (operand : Parameter N ctx) (cells : Readouts N ctx)
    (result : Packed N ctx) (path : (round N wires operand cells result).Path) :
    (round N wires operand cells result).depth (fun _ => 1) path ≤
      RuntimeRound.unitDepthBound (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N :=
  RuntimeRound.Fixed.memberWithMeasuredSuffix_unitDepth_le
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wires N
    (dispatcher N wires operand) (selected_depth_le N wires operand) cells result path

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
