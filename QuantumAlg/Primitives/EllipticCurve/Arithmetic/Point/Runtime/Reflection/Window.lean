/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Reflection.PlacedProgram
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native
import all QuantumAlg.Components.Encoded.Circuit.Reference

/-!
# The uniform reflection child on the entire original runtime bank and Window

The paid quantum modulus, full point frame and retained address/selector
suffix remain in the same physical bank. The original E controls the uniform
code. No new bank preparation, clean-work premise or sampled modulus enters
the syntax. The actual native instruction preserves Store, Hidden and all
original history and Reference coordinates.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace RuntimeReflection.Window
noncomputable section

open Execution EncodedBit
open MeasuredUncompute.Recompute

/-- Physical prefix extension followed by the existing same-bank wire placement. -/
def program (w : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  (RuntimeBank.nativeView w).place
    ((Physical.program w).onBinaryPrefix (RuntimeBank.suffixEncoding w).width)

def step (w : Nat) : RuntimeBank.Prefix w → RuntimeBank.Prefix w :=
  (RuntimeBank.nativeView w).step (fun state => (Physical.step w state.1, state.2))

/-- This literal output retains the complete original address and selector suffix. -/
lemma step_eq (w : Nat) (state : RuntimeBank.Prefix w) :
    step w state =
      let next := Physical.step w (state.1, state.2.1)
      (next.1, (next.2, state.2.2)) := rfl

lemma program_realizes (w : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (program w) environment (step w) :=
  (RuntimeBank.nativeView w).place_realizes
    ((Physical.realizes w environment).onBinaryPrefix (right := RuntimeBank.suffixEncoding w))

def ket {w : Nat} (state : RuntimeBank.Prefix w) :
    NormalizedVector
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.register :=
  NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    ((RuntimeBank.prefixEncoding w).encode state))

lemma program_ket (w : Nat) (environment : OracleModel.empty.Interpretation)
    (state : RuntimeBank.Prefix w) :
    (program w).applyNormalized environment (ket state) = ket (step w state) :=
  (program_realizes w environment).apply_encoded_ket state

lemma retained_suffix (w : Nat) (state : RuntimeBank.Prefix w) :
    (step w state).2.2 = state.2.2 := rfl

/-- Every physical complement coordinate is retained; no zero flag is assumed. -/
lemma retained_complement (w : Nat) (state : RuntimeBank.Prefix w) :
    ((Physical.layout w).grouping ((step w state).1, (step w state).2.1)).2 =
      ((Physical.layout w).grouping (state.1, state.2.1)).2 :=
  Physical.retained_state w (state.1, state.2.1)

lemma modulus_preserved (w : Nat) (state : RuntimeBank.Prefix w) :
    (step w state).1.1 = state.1.1 :=
  Physical.modulus_preserved w (state.1, state.2.1)

/-- The entire original X is reflected under E, using the still-quantum p word. -/
lemma target_word (w : Nat) (state : RuntimeBank.Prefix w) :
    Frame.work2 (step w state).2.1 =
      if (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2.1 then
        MAU.Addition.TTK.Reflection.reflected state.1.1 (Frame.work2 state.2.1)
      else Frame.work2 state.2.1 :=
  Physical.target_word w (state.1, state.2.1)

lemma target_value (w : Nat) (state : RuntimeBank.Prefix w)
    (canonical : (Frame.work2 state.2.1).val < state.1.1.val) :
    (Frame.work2 (step w state).2.1).val =
      if (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2.1 then
        state.1.1.val - 1 - (Frame.work2 state.2.1).val
      else (Frame.work2 state.2.1).val :=
  Physical.target_value w (state.1, state.2.1) canonical

/-- Inactive inputs retain arbitrary original flags, scratch, invalid p and X. -/
lemma inactive (w : Nat) (state : RuntimeBank.Prefix w)
    (disabled : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get state.2.1 = false) :
    step w state = state := by
  rw [step_eq, Physical.inactive w _ disabled]

/-- Static suffix placement charges exactly the original native event sequence. -/
lemma eventTrace (w : Nat) : (program w).eventTrace = (Physical.program w).eventTrace :=
  ((RuntimeBank.nativeView w).place_eventTrace _).trans
    (UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventTrace _ _)

variable {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) {services : ClassicalOracleModel}

def native : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires (program w)

def code : Circuit (Call.Control.model services) ctx ctx false :=
  .unitary (native w sameWires)

def record (store : Store ctx) : Store ctx × (code w sameWires (services := services)).Path :=
  Hybrid.nativeRecord (services := services) (allowAllocation := false)
    (native w sameWires) store

lemma code_execute (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (code w sameWires) (record w sameWires)
      (fun _ => (native w sameWires).matrix environment.quantum) environment :=
  Hybrid.native_hasRecord (native w sameWires) environment

lemma record_read (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape) :
    (record w sameWires (services := services) store).1.read input = store.read input := rfl

def basis (state : RuntimeBank.Prefix w) : ctx.register.Index :=
  basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((RuntimeBank.prefixEncoding w).encode state))

/-- Phase is exact beside arbitrary original Reference and all paid workspace labels. -/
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
end RuntimeReflection.Window
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
