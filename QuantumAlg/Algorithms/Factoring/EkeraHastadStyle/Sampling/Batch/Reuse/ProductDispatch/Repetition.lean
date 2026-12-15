/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed

/-! # Original Ekerå–Håstad reuse with literal dispatch in each chronological round -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

variable (N : Nat)

private abbrev BankWires (ctx : RuntimeCtx .quantum) : Prop :=
  ctx.quantumWires = (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires

private abbrev Packed (ctx : RuntimeCtx .quantum) :=
  CWriteRef ctx (ProductDispatch.packedShape N)

private abbrev Parameter (ctx : RuntimeCtx .quantum) :=
  CInputRef ctx (Circuit.ProductTag.Parameter (modulusBits N))

private abbrev Readouts (ctx : RuntimeCtx .quantum) :=
  Fin (measurementBits N) → CWriteRef ctx (.finite 2)

private abbrev next (ctx : RuntimeCtx .quantum) :=
  RuntimeResults.next (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx

private abbrev context (ctx : RuntimeCtx .quantum) (count : Nat) :=
  RuntimeResults.context (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx count

private def liftParameter {ctx : RuntimeCtx .quantum} (parameter : Parameter N ctx) :
    Parameter N (next N ctx) :=
  parameter.underRetained ctx.canonicalFreshKey (ProductDispatch.packedShape N)
    ctx.canonicalFreshKey_fresh

private def liftCells {ctx : RuntimeCtx .quantum} (cells : Readouts N ctx) :
    Readouts N (next N ctx) :=
  fun index => (cells index).underRetained ctx.canonicalFreshKey (ProductDispatch.packedShape N)
    ctx.canonicalFreshKey_fresh

private def retain (ctx : RuntimeCtx .quantum) :
    Circuit RuntimeRound.Fixed.model ctx (next N ctx) :=
  Circuit.retain (model := RuntimeRound.Fixed.model) ctx ctx.canonicalFreshKey
    (ProductDispatch.packedShape N) ctx.canonicalFreshKey_fresh

private lemma liftWires {ctx : RuntimeCtx .quantum} (wires : BankWires N ctx) :
    BankWires N (next N ctx) :=
  (RuntimeResults.shortDLP_runtimeResult_next_wires
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx).trans wires

private def arm {ctx : RuntimeCtx .quantum} (wires : BankWires N ctx)
    (word : Fin (2 ^ modulusBits N)) : Circuit RuntimeRound.Fixed.model ctx ctx :=
  let raw := ProductDispatch.withFirst N word
  .unitary (RuntimePlacement.memberProgram (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    wires N (parameterUnit raw) (parameterTarget raw))

private def round {ctx : RuntimeCtx .quantum} (wires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx) (destination : Packed N ctx) :
    Circuit RuntimeRound.Fixed.model ctx ctx :=
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  .seq (Circuit.ProductFieldCases.code (width := modulusBits N) parameter (arm N wires))
    (.seq (Circuit.measurementSequence (RuntimeRound.Fixed.readouts m ell width wires cells))
      (.seq (BitWord.instruction (RuntimeRound.Fixed.packing m ell width cells destination))
        (RuntimeRound.Fixed.resetReload m ell width wires N)))

private def atHead {ctx : RuntimeCtx .quantum} (wires : BankWires N ctx)
    (parameter : Parameter N ctx) (cells : Readouts N ctx) :
    Circuit RuntimeRound.Fixed.model (next N ctx) (next N ctx) :=
  round N (liftWires N wires) (liftParameter N parameter) (liftCells N cells)
    (RuntimeResults.head (shortLogBits N) (tradeoffBits N) (arithmeticBits N) ctx)

/-- Retain, execute, and continue in the original order for every chronological member count. -/
def codeFrom (N : Nat) :
    (ctx : RuntimeCtx .quantum) → BankWires N ctx → Parameter N ctx → Readouts N ctx →
      (count : Nat) → Circuit RuntimeRound.Fixed.model ctx (context N ctx count)
  | ctx, _, _, _, 0 => Circuit.id (model := RuntimeRound.Fixed.model) ctx
  | ctx, wires, parameter, cells, count + 1 =>
    (retain N ctx).seq ((atHead N wires parameter cells).seq
      (codeFrom N (next N ctx) (liftWires N wires) (liftParameter N parameter)
        (liftCells N cells) count))

variable (base : RuntimeCtx .quantum)

private def sampledParameter : Parameter N (ProductDispatch.sampled base N) := by
  let stored : CInputRef (ProductDispatch.sampled base N) (ParameterShape N) :=
    .storage (ShorStyle.Canonical.Sampler.Retained.parameterRef base N).toCStorageRef
  exact stored

private def sampledCells (cells : Readouts N base) :
    Readouts N (ProductDispatch.sampled base N) :=
  fun index => ProductDispatch.sampledCell base N (cells index)

private lemma sampledWires (sameWires : BankWires N base) :
    BankWires N (ProductDispatch.sampled base N) :=
  (show (ProductDispatch.sampled base N).quantumWires = base.quantumWires from rfl).trans sameWires

/-- The original retained source feeds the physically accepted first head round. -/
lemma head_eq (sameWires : BankWires N base) (cells : Readouts N base) :
    (retain N (ProductDispatch.sampled base N)).seq
        (atHead N (sampledWires N base sameWires) (sampledParameter N base)
          (sampledCells N base cells)) =
      ProductDispatch.head base N sameWires cells := rfl

/-- Sixteen chronological members write their distinct original packed cells. -/
def rounds (sameWires : BankWires N base) (cells : Readouts N base) :
    Circuit RuntimeRound.Fixed.model (ProductDispatch.sampled base N)
      (context N (ProductDispatch.sampled base N) 16) :=
  codeFrom N (ProductDispatch.sampled base N) (sampledWires N base sameWires)
    (sampledParameter N base) (sampledCells N base cells) 16

/-- The actual reused caller performs the original native source draw before the sixteen rounds. -/
def code (sameWires : BankWires N base) (cells : Readouts N base) :
    Circuit RuntimeRound.Fixed.model base (context N (ProductDispatch.sampled base N) 16) :=
  (ShorStyle.Canonical.Sampler.Retained.circuit (model := RuntimeRound.Fixed.model) base N).seq
    (rounds N base sameWires cells)

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
