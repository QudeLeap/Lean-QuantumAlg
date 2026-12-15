/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native
import all QuantumAlg.Components.Encoded.BitGates.Realization
import all QuantumAlg.Components.Encoded.Circuit.Reference

/-!
# The actual normal test beside the same paid runtime workspace

The existing full-capacity nonzero program executes on the original Window
suffix. Its entire quantum workspace prefix is retained, including arbitrary
coherent modulus words. The existing live enable controls the test and only
the original N changes; both original N and borrowed W are unrestricted.
The physical native instruction retains the complete original classical and
service record. Its construction depends only on width and geometry.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
namespace Multiplication.Normal

noncomputable section

open QuantumAlg Execution EncodedBit
open MeasuredUncompute.Recompute

/-- The same original native nonzero test runs after the retained workspace prefix. -/
def program (w : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  UnitaryCircuit.onCanonicalBinarySuffix (RuntimeWorkspace.encoding w).width
    (Chain.Normal.program (Nat.succ w))

/-- This is the full finite output of that existing normal program. -/
def step (w : Nat) (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, Chain.Normal.step (Nat.succ w) state.2)

lemma program_realizes (w : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (program w) environment (step w) :=
  (Chain.Normal.program_realizes (Nat.succ w) environment).onBinarySuffix
    (left := RuntimeWorkspace.encoding w)

/-- All quantum workspace coordinates remain unchanged, with no modulus restriction. -/
lemma retained_workspace (w : Nat) (state : RuntimeBank.Prefix w) :
    (step w state).1 = state.1 := rfl

lemma retained_other (w : Nat) (state : RuntimeBank.Prefix w)
    (observed : EncodedBit (Window.encoding (Nat.succ w)))
    (outside : (Window.Control.normalBit (Nat.succ w)).wire ≠ observed.wire) :
    observed.get (step w state).2 = observed.get state.2 :=
  Chain.Normal.step_other (Nat.succ w) observed outside state.2

lemma normal_value (w : Nat) (state : RuntimeBank.Prefix w) :
    (Window.Control.normalBit (Nat.succ w)).get (step w state).2 =
      ((Window.Control.normalBit (Nat.succ w)).get state.2 ^^
        Chain.Normal.selected (Nat.succ w) state.2) :=
  Chain.Normal.step_normal (Nat.succ w) state.2

/-- The placed program retains the exact original native event multiplicities. -/
lemma eventCost (w : Nat) :
    (program w).eventCost = (Chain.Normal.program (Nat.succ w)).eventCost :=
  UnitaryCircuit.onCanonicalBinarySuffix_eventCost (RuntimeWorkspace.encoding w).width
    (Chain.Normal.program (Nat.succ w))

lemma quantumTime (w : Nat) :
    (program w).evaluatedEventDepth Resource.Event.quantumDuration =
      2 * Nat.succ w + Word.OneDirtyLayout.gateCount (Nat.succ w + 1) + 1 :=
  (UnitaryCircuit.onCanonicalBinarySuffix_evaluatedEventDepth
    (RuntimeWorkspace.encoding w).width Resource.Event.quantumDuration
    (Chain.Normal.program (Nat.succ w))).trans (Chain.Normal.program_quantumTime (Nat.succ w))

def ket {w : Nat} (state : RuntimeBank.Prefix w) :
    NormalizedVector
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.register :=
  NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    ((RuntimeBank.prefixEncoding w).encode state))

lemma program_ket (w : Nat) (environment : OracleModel.empty.Interpretation)
    (state : RuntimeBank.Prefix w) :
    (program w).applyNormalized environment (ket state) = ket (step w state) :=
  (program_realizes w environment).apply_encoded_ket state

variable {ctx : RuntimeCtx .quantum} (w : Nat)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires) {services : ClassicalOracleModel}

def native : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires (program w)

def code (allowAllocation : Bool) :
    Circuit (Call.Control.model services) ctx ctx allowAllocation :=
  .unitary (native w sameWires)

def record (allowAllocation : Bool) (store : Store ctx) :
    Store ctx × (code w sameWires allowAllocation (services := services)).Path :=
  Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
    (native w sameWires) store

lemma code_execute (allowAllocation : Bool)
    (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (code w sameWires allowAllocation)
      (record w sameWires allowAllocation)
      (fun _ => (native w sameWires).matrix environment.quantum) environment :=
  Hybrid.native_hasRecord (native w sameWires) environment

lemma record_read (allowAllocation : Bool) (store : Store ctx) {shape : CShape}
    (input : CInputRef ctx shape) :
    (record w sameWires allowAllocation (services := services) store).1.read input =
      store.read input := rfl

def basis (state : RuntimeBank.Prefix w) : ctx.register.Index :=
  basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((RuntimeBank.prefixEncoding w).encode state))

/-- The actual program is phase exact on complete labels and arbitrary external Reference. -/
lemma native_reference (environment : OracleModel.empty.Interpretation)
    (state : RuntimeBank.Prefix w) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor ((native w sameWires).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basis w sameWires state, reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basis w sameWires (step w state), reference)).vec :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout sameWires
    (program w) environment state (step w state) (program_ket w environment state) reference

end
end Multiplication.Normal
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
