/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Resources
import all QuantumAlg.Components.Encoded.BitGates.Predicate.Negative

/-!
# Native sparse additions selected by retained controls

The intrinsic sparse modular adder is bracketed by actual selector gates.
Ordinary addition reads the enable bit; exceptional addition reads enable
and the negated normal bit. All retained systems return unchanged.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Native

noncomputable section

open EncodedBit GateSpec Arithmetic.Sparse Arithmetic.Sparse.Horner

private lemma bracket_step {Data : Type} {encoding : BinaryLabelEncoding Data}
    (guard : GateSpec encoding) (body : List (GateSpec encoding)) (state : Data) :
    stepList ([guard] ++ body ++ [guard]) state =
      guard.step (stepList body (guard.step state)) := by
  rw [stepList_append, stepList_append]
  rfl

private lemma bracket_map {First Second : Type} (action : First → Second)
    (guard : First) (body : List First) :
    ([guard] ++ body ++ [guard]).map action =
      [action guard] ++ body.map action ++ [action guard] := by
  rw [List.map_append, List.map_append]
  rfl

variable (params : Arithmetic.Sparse.Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)

private def selectorCopy (selector : EncodedBit saved) : GateSpec (operandEncoding params saved) :=
  .cnot (operandSavedBit params saved selector) (operandLatchBit params saved)
    (operandSaved_latch_ne params saved selector)

private lemma selectorCopy_step (selector : EncodedBit saved)
    (source target : Word params) (reduction latch work : Bool) (retained : Saved) :
    (selectorCopy params saved selector).step
        ((((source, target), reduction), (latch, work)), retained) =
      ((((source, target), reduction), (latch ^^ selector.get retained, work)), retained) := by
  change cnotStep (operandSavedBit params saved selector) (operandLatchBit params saved) _ = _
  rw [cnotStep, operandSavedBit_get]
  cases selected : selector.get retained
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    rfl
  · simp only [↓reduceIte, operandLatchBit_flip, Bool.xor_true]
    rfl

/-- The exact original native modular addition is bracketed by two paid selector copies. -/
def gates (selector : EncodedBit saved) : List (GateSpec (operandEncoding params saved)) :=
  [selectorCopy params saved selector] ++ operandAdditionGates params saved ++
    [selectorCopy params saved selector]

/-- The loaded source and retained selector are real quantum systems on the same existing bank. -/
def program (selector : EncodedBit saved) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (gates params saved selector)

private lemma gates_step (selector : EncodedBit saved) (state : OperandRegisters params Saved) :
    stepList (gates params saved selector) state =
      (selectorCopy params saved selector).step (stepList (operandAdditionGates params saved)
        ((selectorCopy params saved selector).step state)) :=
  bracket_step _ _ _

/-- Complete raw semantics, without imposing any canonical input premise. -/
lemma program_realizes (selector : EncodedBit saved)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved)
      (program params saved selector) environment
      (stepList (gates params saved selector)) :=
  realizesList (QubitLayout.canonical _) .empty _ environment

private lemma addition_admitted (source target : Word params) (selected : Bool) (retained : Saved)
    (sourceCanonical : selected = true → Canonical params source)
    (targetCanonical : selected = true → Canonical params target) :
    stepList (operandAdditionGates params saved)
        ((((source, target), false), (selected, false)), retained) =
      ((((source, if selected then ModularAddition.modularSumWord params source target else target),
        false), (selected, false)), retained) := by
  cases selected with
  | false =>
      exact (operandAdditionGates_step params saved _).trans
        (congrArg (fun frame => (frame, retained))
          (ModularAddition.Controlled.controlledAddition_of_selector_false params _ rfl))
  | true =>
      exact operandAddition_clean_canonical params saved source target (sourceCanonical rfl)
        (targetCanonical rfl) true retained

/-- Only active canonical sectors need residue premises; the loaded word and every flag return. -/
lemma gates_admitted (selector : EncodedBit saved) (source target : Word params) (retained : Saved)
    (sourceCanonical : selector.get retained = true → Canonical params source)
    (targetCanonical : selector.get retained = true → Canonical params target) :
    stepList (gates params saved selector) ((((source, target), false), (false, false)), retained) =
      ((((source, if selector.get retained then ModularAddition.modularSumWord params source target
        else target), false), (false, false)), retained) := by
  let selected := selector.get retained
  let output := if selected then ModularAddition.modularSumWord params source target else target
  let before : OperandRegisters params Saved :=
    ((((source, target), false), (selected, false)), retained)
  let after : OperandRegisters params Saved :=
    ((((source, output), false), (selected, false)), retained)
  have first : (selectorCopy params saved selector).step
      ((((source, target), false), (false, false)), retained) = before :=
    (selectorCopy_step params saved selector source target false false false retained).trans
      (congrArg (fun bit : Bool => ((((source, target), false), (bit, false)), retained))
        (Bool.false_xor selected))
  have body : stepList (operandAdditionGates params saved) before = after :=
    addition_admitted params saved source target selected retained sourceCanonical targetCanonical
  have last : (selectorCopy params saved selector).step after =
      ((((source, output), false), (false, false)), retained) :=
    (selectorCopy_step params saved selector source output false selected false retained).trans
      (congrArg (fun bit : Bool => ((((source, output), false), (bit, false)), retained))
        (Bool.xor_self selected))
  exact (gates_step params saved selector _).trans
    ((congrArg (selectorCopy params saved selector).step
      ((congrArg (stepList (operandAdditionGates params saved)) first).trans body)).trans last)

/-- The inactive selector admits arbitrary binary operands and retains all complete caller data. -/
lemma gates_inactive (selector : EncodedBit saved) (source target : Word params) (retained : Saved)
    (inactive : selector.get retained = false) :
    stepList (gates params saved selector) ((((source, target), false), (false, false)), retained) =
      ((((source, target), false), (false, false)), retained) := by
  have impossible : selector.get retained = true → False := by simp only [inactive]; decide
  simpa only [inactive, Bool.false_eq_true, ↓reduceIte] using
    gates_admitted params saved selector source target retained
      (fun active => (impossible active).elim) (fun active => (impossible active).elim)

/-- Every realized native occurrence remains in the actual sequential event word. -/
lemma program_eventTrace (selector : EncodedBit saved) :
    (program params saved selector).eventTrace =
      [.gate .cnot] ++ (operandAdditionProgram params saved).eventTrace ++ [.gate .cnot] := by
  have original := programList_eventTrace
    (QubitLayout.canonical (operandEncoding params saved).width)
    .empty (gates params saved selector)
  have middle := programList_eventTrace (QubitLayout.canonical (operandEncoding params saved).width)
    .empty (operandAdditionGates params saved)
  exact original.trans ((bracket_map (event .empty) (selectorCopy params saved selector)
    (operandAdditionGates params saved)).trans
      (congrArg (fun events => [.gate .cnot] ++ events ++ [.gate .cnot]) middle.symm))

end

end Point.Window.Query.Sparse.Native
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Native

namespace Exceptional

noncomputable section

open EncodedBit GateSpec Arithmetic.Sparse Arithmetic.Sparse.Horner

variable (params : Arithmetic.Sparse.Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)

private lemma saved_ne (enable normal : EncodedBit saved)
    (distinct : enable.wire ≠ normal.wire) :
    (operandSavedBit params saved enable).wire ≠ (operandSavedBit params saved normal).wire := by
  intro same
  apply distinct
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (ModularAddition.Controlled.selectorEncoding params).width + enable.wire.val =
    (ModularAddition.Controlled.selectorEncoding params).width + normal.wire.val at positions
  omega

private def guard (enable normal : EncodedBit saved) (distinct : enable.wire ≠ normal.wire) :
    List (GateSpec (operandEncoding params saved)) :=
  negativeConjunction (operandSavedBit params saved enable) (operandSavedBit params saved normal)
    (operandLatchBit params saved) (saved_ne params saved enable normal distinct)
    (operandSaved_latch_ne params saved enable) (operandSaved_latch_ne params saved normal)

private lemma guard_step (enable normal : EncodedBit saved)
    (distinct : enable.wire ≠ normal.wire) (source target : Word params)
    (reduction latch work : Bool) (retained : Saved) :
    stepList (guard params saved enable normal distinct)
        ((((source, target), reduction), (latch, work)), retained) =
      ((((source, target), reduction),
        (latch ^^ (enable.get retained && Bool.not (normal.get retained)), work)), retained) := by
  rw [guard, negativeConjunction_step]
  change (if enable.get retained && Bool.not (normal.get retained) then
    (operandLatchBit params saved).flip ((((source, target), reduction), (latch, work)), retained)
    else ((((source, target), reduction), (latch, work)), retained)) = _
  rw [operandLatchBit_flip]
  generalize (enable.get retained && Bool.not (normal.get retained)) = selected
  cases selected <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true] <;> rfl

/-- The actual E and negative N guards use the original clean selector latch. -/
def gates (enable normal : EncodedBit saved) (distinct : enable.wire ≠ normal.wire) :
    List (GateSpec (operandEncoding params saved)) :=
  guard params saved enable normal distinct ++ operandAdditionGates params saved ++
    guard params saved enable normal distinct

/-- Same existing bank and source word, with two retained physical quantum controls. -/
def program (enable normal : EncodedBit saved) (distinct : enable.wire ≠ normal.wire) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (gates params saved enable normal distinct)

private lemma sandwich_step {Data : Type} {encoding : BinaryLabelEncoding Data}
    (before body : List (GateSpec encoding)) (state : Data) :
    stepList (before ++ body ++ before) state =
      stepList before (stepList body (stepList before state)) := by
  rw [stepList_append, stepList_append]

/-- Unrestricted full raw basis action of the real instructions. -/
lemma program_realizes (enable normal : EncodedBit saved)
    (distinct : enable.wire ≠ normal.wire) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved)
      (program params saved enable normal distinct)
      environment (stepList (gates params saved enable normal distinct)) :=
  realizesList (QubitLayout.canonical _) .empty _ environment

/-- Canonical residues are required only on E and not N; all other operands remain arbitrary. -/
lemma gates_admitted (enable normal : EncodedBit saved) (distinct : enable.wire ≠ normal.wire)
    (source target : Word params) (retained : Saved)
    (sourceCanonical : (enable.get retained && Bool.not (normal.get retained)) = true →
      Canonical params source)
    (targetCanonical : (enable.get retained && Bool.not (normal.get retained)) = true →
      Canonical params target) :
    stepList (gates params saved enable normal distinct)
        ((((source, target), false), (false, false)), retained) =
      ((((source, if enable.get retained && Bool.not (normal.get retained) then
        ModularAddition.modularSumWord params source target else target), false),
        (false, false)), retained) := by
  let selected := enable.get retained && Bool.not (normal.get retained)
  let output := if selected then ModularAddition.modularSumWord params source target else target
  let before : OperandRegisters params Saved :=
    ((((source, target), false), (selected, false)), retained)
  let after : OperandRegisters params Saved :=
    ((((source, output), false), (selected, false)), retained)
  have first : stepList (guard params saved enable normal distinct)
      ((((source, target), false), (false, false)), retained) = before :=
    (guard_step params saved enable normal distinct source target false false false retained).trans
      (congrArg (fun bit : Bool => ((((source, target), false), (bit, false)), retained))
        (Bool.false_xor selected))
  have body : stepList (operandAdditionGates params saved) before = after :=
    Native.addition_admitted params saved source target selected retained
      sourceCanonical targetCanonical
  have last : stepList (guard params saved enable normal distinct) after =
      ((((source, output), false), (false, false)), retained) :=
    (guard_step params saved enable normal distinct source output false selected false
      retained).trans
      (congrArg (fun bit : Bool => ((((source, output), false), (bit, false)), retained))
        (Bool.xor_self selected))
  exact (sandwich_step _ _ _).trans
    ((congrArg (stepList (guard params saved enable normal distinct))
      ((congrArg (stepList (operandAdditionGates params saved)) first).trans body)).trans last)

end

end Exceptional

end Point.Window.Query.Sparse.Native
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
