/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Around

/-!
# Actual five-phase complete Fold records and preserved source reads

Every Store below is the output of the preceding paid phase of the fixed
program. The two flag-X phases stay separate. Both native directions retain
fresh copy/clear records and both real mutate/restore pairs. These are
mathematical execution records of the fixed code, not circuit builders.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Keep the actual chronological paths of all five complete original forward phases. -/
def forwardRecord (store : Store ctx) :
    Store ctx × (forward (services := services) role within sameWires refs scratch).Path :=
  let half := negativeRecord (services := services)
    role within sameWires scratch false refs.half (halfBody within) store
  let low := nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half)
    (lowBody within) half.1
  let firstFlag := nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half)
    flagBody low.1
  let secondFlag := nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half)
    flagBody firstFlag.1
  let reflection := negativeRecord (services := services)
    role within sameWires scratch false refs.plus
    (reflectionBody within) secondFlag.1
  (reflection.1, (half.2, (low.2, (firstFlag.2, (secondFlag.2, reflection.2)))))

/-- Reverse phase order uses real newly generated records and reversed complete native words. -/
def backwardRecord (store : Store ctx) :
    Store ctx × (backward (services := services) role within sameWires refs scratch).Path :=
  let reflection := negativeRecord (services := services)
    role within sameWires scratch true refs.plus
    (reflectionBody within) store
  let firstFlag := nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half)
    flagBody reflection.1
  let secondFlag := nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half)
    flagBody firstFlag.1
  let low := nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half)
    (lowBody within) secondFlag.1
  let half := negativeRecord (services := services)
    role within sameWires scratch true refs.half (halfBody within) low.1
  (half.1, (reflection.2, (firstFlag.2, (secondFlag.2, (low.2, half.2)))))

/-- The complete actual forward record preserves every separated caller structural read. -/
lemma forwardRecord_frame (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (forwardRecord (services := services) role within sameWires refs scratch store).1.read
        observed = store.read observed := by
  let afterHalf : Store ctx :=
    (negativeRecord (services := services)
      role within sameWires scratch false refs.half (halfBody within) store).1
  let afterLow : Store ctx :=
    (nativeRecord (services := services) role within sameWires scratch false (readWord refs.half)
      (lowBody within) afterHalf).1
  let afterFirstFlag : Store ctx :=
    (nativeRecord (services := services) role within sameWires scratch false (readWord refs.half)
      flagBody afterLow).1
  let afterSecondFlag : Store ctx :=
    (nativeRecord (services := services) role within sameWires scratch false (readWord refs.half)
      flagBody afterFirstFlag).1
  change (negativeRecord (services := services) role within sameWires scratch false refs.plus
    (reflectionBody within) afterSecondFlag).1.read observed = store.read observed
  rw [negativeRecord_frame (services := services) role within sameWires scratch false refs.plus
    (reflectionBody within) afterSecondFlag observed plusSeparate scratchSeparate]
  change (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half)
    flagBody afterFirstFlag).1.read observed = store.read observed
  rw [nativeRecord_read (services := services)
    role within sameWires scratch false (readWord refs.half)
    flagBody afterFirstFlag observed scratchSeparate]
  change (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half)
    flagBody afterLow).1.read observed = store.read observed
  rw [nativeRecord_read (services := services)
    role within sameWires scratch false (readWord refs.half)
    flagBody afterLow observed scratchSeparate]
  change (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half)
    (lowBody within) afterHalf).1.read observed = store.read observed
  rw [nativeRecord_read (services := services)
    role within sameWires scratch false (readWord refs.half)
    (lowBody within) afterHalf observed scratchSeparate]
  exact negativeRecord_frame (services := services) role within sameWires scratch false refs.half
    (halfBody within) store observed halfSeparate scratchSeparate

/-- Original p remains the same actual readable value after the full forward Fold record. -/
lemma forwardRecord_input (store : Store ctx) (separate : Constants.Separate refs)
    (scratchSeparate : scratch.key ∉ refs.input.storageKeys) :
    (forwardRecord (services := services) role within sameWires refs scratch store).1.read
        refs.input = store.read refs.input :=
  forwardRecord_frame (services := services) role within sameWires refs scratch store refs.input
    separate.input_avoids_half separate.input_avoids_plus scratchSeparate

/-- The actual reverse record preserves separated caller data through its fresh chronology. -/
lemma backwardRecord_frame (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (backwardRecord (services := services) role within sameWires refs scratch store).1.read
        observed = store.read observed := by
  let afterReflection : Store ctx :=
    (negativeRecord (services := services) role within sameWires scratch true refs.plus
      (reflectionBody within) store).1
  let afterFirstFlag : Store ctx :=
    (nativeRecord (services := services) role within sameWires scratch true (readWord refs.half)
      flagBody afterReflection).1
  let afterSecondFlag : Store ctx :=
    (nativeRecord (services := services) role within sameWires scratch true (readWord refs.half)
      flagBody afterFirstFlag).1
  let afterLow : Store ctx :=
    (nativeRecord (services := services) role within sameWires scratch true (readWord refs.half)
      (lowBody within) afterSecondFlag).1
  change (negativeRecord (services := services) role within sameWires scratch true refs.half
    (halfBody within) afterLow).1.read observed = store.read observed
  rw [negativeRecord_frame (services := services) role within sameWires scratch true refs.half
    (halfBody within) afterLow observed halfSeparate scratchSeparate]
  change (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half)
    (lowBody within) afterSecondFlag).1.read observed = store.read observed
  rw [nativeRecord_read (services := services)
    role within sameWires scratch true (readWord refs.half)
    (lowBody within) afterSecondFlag observed scratchSeparate]
  change (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half)
    flagBody afterFirstFlag).1.read observed = store.read observed
  rw [nativeRecord_read (services := services)
    role within sameWires scratch true (readWord refs.half)
    flagBody afterFirstFlag observed scratchSeparate]
  change (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half)
    flagBody afterReflection).1.read observed = store.read observed
  rw [nativeRecord_read (services := services)
    role within sameWires scratch true (readWord refs.half)
    flagBody afterReflection observed scratchSeparate]
  exact negativeRecord_frame (services := services) role within sameWires scratch true refs.plus
    (reflectionBody within) store observed plusSeparate scratchSeparate

/-- The same real original p reference remains readable after the complete fresh reverse. -/
lemma backwardRecord_input (store : Store ctx) (separate : Constants.Separate refs)
    (scratchSeparate : scratch.key ∉ refs.input.storageKeys) :
    (backwardRecord (services := services) role within sameWires refs scratch store).1.read
        refs.input = store.read refs.input :=
  backwardRecord_frame (services := services) role within sameWires refs scratch store refs.input
    separate.input_avoids_half separate.input_avoids_plus scratchSeparate

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
