/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.Shape
import all QuantumAlg.Core.Execution.Store

/-!
# Structural reads of the elliptic-curve input record

Every operand is a projection of the same existing input record. The modulus
and points remain read-only values. Coordinate unpacking, writable copies and
arithmetic are separate instructions in the consuming program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Input

open Execution

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width scalarWidth : Nat}
  (input : CInputRef ctx (shape width scalarWidth))

/-- Read the supplied modulus, without producing a writable modulus cell. -/
def modulusRef : CInputRef ctx (.unsignedWord (width + 1)) :=
  .first (.first input)

/-- Read the supplied first curve coefficient. -/
def coefficientARef : CInputRef ctx (.unsignedWord width) :=
  .first (.second (.first input))

/-- Read the supplied second curve coefficient. -/
def coefficientBRef : CInputRef ctx (.unsignedWord width) :=
  .second (.second (.first input))

/-- Read the complete original generator encoding. -/
def generatorRef : CInputRef ctx (.ellipticCurvePoint width) :=
  .first (.first (.second input))

/-- Read the complete original target encoding. -/
def targetRef : CInputRef ctx (.ellipticCurvePoint width) :=
  .second (.first (.second input))

/-- Read the actual supplied subgroup order for a later paid comparison. -/
def orderRef : CInputRef ctx (.unsignedWord (scalarWidth + 1)) :=
  .second (.second input)

variable (store : Store ctx)

/-- The modulus operand reads precisely the modulus in the input record. -/
lemma read_modulusRef :
    store.read (modulusRef input) = Value.modulus (store.read input) := rfl

/-- The first coefficient operand reads precisely its input field. -/
lemma read_coefficientARef :
    store.read (coefficientARef input) = Value.coefficientA (store.read input) := rfl

/-- The second coefficient operand reads precisely its input field. -/
lemma read_coefficientBRef :
    store.read (coefficientBRef input) = Value.coefficientB (store.read input) := rfl

/-- The generator operand retains the entire original nominal point. -/
lemma read_generatorRef :
    store.read (generatorRef input) = Value.generator (store.read input) := rfl

/-- The target operand retains the entire original nominal point. -/
lemma read_targetRef :
    store.read (targetRef input) = Value.target (store.read input) := rfl

/-- The order operand reads runtime data rather than a mathematical certificate. -/
lemma read_orderRef :
    store.read (orderRef input) = Value.order (store.read input) := rfl

end QuantumAlg.ClassicalRoutines.EllipticCurve.Input
