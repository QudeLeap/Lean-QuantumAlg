/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair

/-!
# Affine-coordinate loading from two actual stored words

Each coordinate bit is read from its original unsigned-word operand and
copied into a separate lexical bit cell. The existing parallel X correction
acts on the complete X/Y words. The original Store is retained after those
cells are released; the complete path, service state, history and reference
remain in the execution equation. Coordinate values occur only in the
mathematical interpretation of the fixed circuit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

namespace Stored

open Execution Gate.ClassicalMask EncodedBit.WindowLookup

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {capacity : Nat}

/-- Two structural sources are read directly, without constructing a packed classical word. -/
def inputs (x y : CInputRef ctx (.unsignedWord capacity)) :
    Fin (capacity + capacity) → CInputRef ctx .bit :=
  WordPair.inputs x y

/-- The actual word value is used only to interpret the selected quantum operator. -/
def value (source : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx) :
    Fin (2 ^ capacity) :=
  WordPair.value source store

lemma inputs_read (x y : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx)
    (index : Fin (capacity + capacity)) :
    (store.read (inputs x y index)).toBool =
      (constant (value x store) (value y store)).val.testBit index.val :=
  WordPair.inputs_read x y store index

variable (bank : OwnedBank ctx) (physical : QubitLayout (encoding capacity).width)
  (positions : Fin (capacity + capacity) ↪ Fin bank.count)
  (placement : ∀ index, physical.toQuantum.wire ((word capacity).bit index).wire =
    bank.layout.wire (positions index))

/-- The selected X/Y positions belong to this actual existing quantum entry. -/
def target : OwnedTarget ctx (capacity + capacity) :=
  WordPair.target bank physical (word capacity) positions placement

/-- Fixed paid copies and fixed binary X/identity arms load both runtime coordinates. -/
def code (x y : CInputRef ctx (.unsignedWord capacity)) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx :=
  WordPair.code bank physical (word capacity) positions placement x y services

variable (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

/-- The same full native word interprets each returned input Store, including every high bit. -/
def operator (x y : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  WordPair.operator physical (word capacity) sameWires (word_distinct capacity)
    x y store environment

lemma nativeMask_eq (x y : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) :
    (target bank physical positions placement).nativeMaskOperator environment
        (fun index => (store.read (inputs x y index)).toBool) =
      operator physical sameWires x y store environment :=
  WordPair.nativeMask_eq bank physical (word capacity) positions placement sameWires
    (word_distinct capacity) x y store environment

/-- Paid loading preserves the full caller Store and the actual complete correlated history. -/
lemma code_execute (x y : CInputRef ctx (.unsignedWord capacity))
    (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    ∃ path : Store ctx → (code bank physical positions placement x y services).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (code bank physical positions placement x y services).execute environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            (operator physical sameWires x y entry.1 environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              (entry.1, (entry.2.1, (entry.2.2, path entry.1))) :=
  WordPair.code_execute bank physical (word capacity) positions placement sameWires
    (word_distinct capacity) x y services environment

end

end Stored

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
