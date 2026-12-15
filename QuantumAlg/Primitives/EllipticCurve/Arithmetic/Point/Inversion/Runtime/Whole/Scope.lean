/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.Scope
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Selected

/-!
# Capacity-only fixed runtime EEA arm construction and actual paid width scope

Public capacity w builds every child at indices 0 through C=w+1 before
execution. The complete fixed children retain the same real original p
reference, quantum bank and constant/scratch cells. Each supported core
retains the complete paired cycles and clock decoder. The existing actual
Size scope and counter dispatcher select the child and clean/pop their
three protected controls. No Nat p or inversion witness selects syntax.

The finite list retains all fixed children, including inactive and
invalid-width arms. Their syntax and resource bounds are separate from
the execution equations below.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (backwards : Bool)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Each complete static child uses only its public finite arm index, never an input value. -/
def arms (index : Fin (w + 2)) : Circuit (StoredBits.model services) ctx ctx false :=
  let within : index.val ≤ w + 1 := by have := index.isLt; omega
  if backwards then
    Whole.backward (services := services) (width := index.val) role within sameWires refs scratch
  else
    Whole.forward (services := services) (width := index.val) role within sameWires refs scratch

/-- Store every fixed child, including those that a particular execution does not enter. -/
def storedChildren : List (Circuit (StoredBits.model services) ctx ctx false) :=
  List.ofFn (arms (services := services) role backwards sameWires refs scratch)

lemma storedChildren_length :
    (storedChildren (services := services) role backwards sameWires refs scratch).length = w + 2 :=
  List.length_ofFn

/-- Proof-only location of a source fiber in the already stored complete finite child table. -/
def sourceIndex (value : Fin (2 ^ (w + 1))) : Fin (w + 2) :=
  ⟨value.val.size, by have bounded := Nat.size_le.mpr value.isLt; omega⟩

/-- The true original source fits its actual paid-selected intrinsic width, including p=0. -/
lemma sourceIndex_fits (value : Fin (2 ^ (w + 1))) :
    value.val < 2 ^ (sourceIndex value).val :=
  Nat.lt_size_self value.val

/-- A supported nontrivial modulus reaches an actual intrinsic child of width at least two. -/
lemma sourceIndex_nontrivial (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val) :
    2 ≤ (sourceIndex value).val := by
  have monotone := Nat.size_le_size nontrivial
  exact monotone

/-- Actual paid original-p Size, protected fixed counter selection, cleanup and all real pops. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  ClassicalRoutines.CounterDispatch.Scope.code (model := StoredBits.model services)
    w refs.input (arms (services := services) role backwards sameWires refs scratch)

/-- Mathematical complete execution of the already fixed code on one supported original-p fiber.
Actual Size, the selected full child, every cleanup, every old/new history and all pops remain. -/
def selectedExecution (environment : (StoredBits.model services).Environment)
    (Reference : Register) (value : Fin (2 ^ (w + 1)))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    State ctx Reference (services.HiddenState ×
      (History × (code (services := services) role backwards sameWires refs scratch).Path)) :=
  let loaded := (ClassicalRoutines.BitWidth.Size.Scope.code
    (model := StoredBits.model services) w
    (ClassicalRoutines.CounterDispatch.Scope.inputInTag w refs.input)
    (ClassicalRoutines.CounterDispatch.Scope.tagInTag (ctx := ctx) w)).execute
      environment Reference
      (state.pushWorkspace (ClassicalRoutines.CounterDispatch.Frame.tagKey ctx)
        (.unsignedWord (ClassicalRoutines.CounterDispatch.Scope.controlWidth w))
        ctx.canonicalFreshKey_fresh)
  let clear := Native.leaf (model := StoredBits.model services) (allowAllocation := true)
    (clearWordOp (ClassicalRoutines.CounterDispatch.Scope.tagInTag (ctx := ctx) w))
  State.popWorkspace (ClassicalRoutines.CounterDispatch.Frame.tagKey ctx)
    (.unsignedWord (ClassicalRoutines.CounterDispatch.Scope.controlWidth w))
    ctx.canonicalFreshKey_fresh
    ((clear.execute environment Reference
      (ClassicalRoutines.CounterDispatch.Scope.selectedCounterExecution
        (model := StoredBits.model services) w
        (arms (services := services) role backwards sameWires refs scratch)
        environment Reference value.val.size
        loaded)).mapHistory (fun history =>
          (history.1, (history.2.1.1.1,
            (history.2.1.1.2, (history.2.1.2, history.2.2))))))

/-- Paid actual Size selects m=size(p) on its supported source fiber with all histories retained. -/
lemma whole_code_execute_selected (environment : (StoredBits.model services).Environment)
    (Reference : Register) (value : Fin (2 ^ (w + 1)))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read refs.input).toNat = value.val) :
    (code (services := services) role backwards sameWires refs scratch).execute
        environment Reference state =
      Whole.Scope.selectedExecution (services := services) role backwards sameWires refs scratch
        environment Reference value state :=
  ClassicalRoutines.CounterDispatch.Scope.code_execute_selected
    (model := StoredBits.model services) w refs.input
    (arms (services := services) role backwards sameWires refs scratch)
    environment Reference value state fixed

variable {outer : RuntimeCtx .quantum}

/-- Lift the genuine old scratch through the two actual common-word workspace nodes. -/
def scratchInConstants (scratch : CWriteRef outer .bit) :
    CWriteRef (Constants.Scope.context outer (w + 1)) .bit :=
  (scratch.underWorkspace (Constants.Scope.plusKey outer) (.unsignedWord ((w + 1) + 3))
    outer.canonicalFreshKey_fresh).underWorkspace (Constants.Scope.halfKey outer (w + 1))
      (.unsignedWord ((w + 1) + 3))
        (Constants.Scope.plusCtx outer (w + 1)).canonicalFreshKey_fresh

/-- The same full ordered bank wires survive both genuine classical-only allocations. -/
lemma sameWires_constants
    (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires) :
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      (Constants.Scope.context outer (w + 1)).quantumLayout.wires :=
  same.trans (Constants.Scope.context_quantumWires outer (w + 1)).symm

/-- Two owned UInt(C+3) cells, four actual prepare operations, paid fixed dispatch, then two clears
and both real pops. The separately owned bank seed and scratch lifetime belong outside this code. -/
def withConstants (role : FoldPlacement.Role) (backwards : Bool)
    (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires)
    (input : CInputRef outer (.unsignedWord (w + 1))) (scratch : CWriteRef outer .bit) :
    Circuit (StoredBits.model services) outer outer :=
  Constants.Scope.code (model := StoredBits.model services) input
    (code (services := services) role backwards (sameWires_constants same)
      (Constants.Scope.refs input)
      (scratchInConstants scratch))

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
