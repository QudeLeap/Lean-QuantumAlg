/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse.Forward
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native.Stored

/-!
# Fixed sparse children of the common measured arithmetic call

The actual intrinsic EEA and sparse Horner programs are placed in the existing
complete Window bank. Their intrinsic widths and the caller's capacity remain
separate. The original full-capacity numerator reset, paid stored-mask phase,
and swap execute through the one shared call chronology. No runtime workspace,
new quantum bank or input-dependent circuit family is introduced here.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse

noncomputable section

open Execution EncodedBit

/-- Static sparse specialization and the actual existing bank and feedback storage. -/
structure Parameters (params : Arithmetic.Sparse.Parameters) (capacity : Nat)
    (ctx : RuntimeCtx .quantum) where
  within : Arithmetic.Sparse.width params ≤ capacity
  odd : Arithmetic.Sparse.modulus params % 2 = 1
  nontrivial : 1 < Arithmetic.Sparse.modulus params
  sameWires : (QubitLayout.canonical (Window.encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires
  bank : OwnedBank ctx
  positions : Fin capacity ↪ Fin bank.count
  placement : ∀ index,
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum.wire
        ((Phase.Window.word capacity .numerator).bit index).wire =
      bank.layout.wire (positions index)
  results : Reset.Storage.ResultFrame ctx capacity
  scratch : CWriteRef ctx .bit
  stream : Fin 2
  width : Nat
  widthBound : width ≤ 15

namespace Parameters

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

include physical in
/-- The intrinsic EEA width fits by the actual sparse modulus bound. -/
lemma inversionWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity :=
  (Nat.size_le.mpr (Arithmetic.Sparse.modulus_lt_capacity params)).trans physical.within

/-- The complete original Window occupies these exact existing physical positions. -/
def windowPlacement : Control.Placement capacity ctx where
  position :=
    { toFun := positionsOfEqualWires
        (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
      inj' := (positionsOfEqualWires
        (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires).injective }
  dimensions := by
    intro index
    exact (congrArg QuantumWire.dimension (wireAtCorrespondingPosition
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
      ctx.quantumLayout physical.sameWires index)).symm

/-- Division retains actual E; multiplication retains the original independent N. -/
def selector : Kind → Save.Inactive.Selected.Selector capacity
  | .division => Save.Inactive.Control.enable capacity
      (Phase.Enable.capacity_pos params physical.within)
  | .multiplication => Save.Inactive.Control.normal capacity

lemma selector_window (kind : Kind) :
    Window.pointBit capacity (physical.selector kind).bit = windowSelector capacity kind := by
  cases kind with
  | division => exact Save.Inactive.Control.enable_window capacity _
  | multiplication => rfl

/-- Each selected save control lies outside the whole actual sparse arithmetic subsystem. -/
lemma selector_save_outside (kind : Kind) :
    (physical.selector kind).bit.wire ∉
      Set.range (Placement.subsystem physical.within Save.Sparse.Selected.ports).wires := by
  cases kind with
  | division => exact Save.Sparse.Control.enable_outside params physical.within _
  | multiplication => exact Save.Sparse.Control.normal_outside physical.within

/-- The same selected phase control lies outside its genuine recomputation subsystem. -/
lemma selector_phase_outside (kind : Kind) :
    (physical.selector kind).bit.wire ∉
      Set.range (Placement.subsystem physical.within Phase.Sparse.ports).wires := by
  cases kind with
  | division =>
      exact Phase.Enable.outside physical.within Phase.Sparse.ports
        (Phase.Enable.capacity_pos params physical.within)
  | multiplication => exact Phase.Sparse.normal_outside physical.within

include physical in
/-- The phase control stays separate from every bit of the complete saved word. -/
lemma selector_saved (kind : Kind) (index : Fin capacity) :
    (windowSelector capacity kind).wire ≠
      ((Phase.Window.word capacity .work1).bit index).wire := by
  rw [← physical.selector_window kind]
  exact Phase.Window.control_word_ne (physical.selector kind).bit
    (physical.selector kind).outsideTarget index

/-- The original existing owned numerator and full result mask instantiate the common layout. -/
def frame : Layout (Window.encoding capacity) capacity ctx where
  physical := QubitLayout.canonical _
  sameWires := physical.sameWires
  window := physical.windowPlacement
  words := Phase.Window.word capacity
  wordPosition := by intro port index; rfl
  selector := windowSelector capacity
  selectorPosition := by intro kind; rfl
  selectorSaved := physical.selector_saved
  bank := physical.bank
  resultPositions := physical.positions
  resultPlacement := physical.placement
  results := physical.results
  phaseScratch := physical.scratch

/-- Build the genuine normal EEA intrinsically, then place it in the whole Window bank. -/
def normalProgram := Window.suffixProgram capacity
  (Inversion.Normal.program (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial)

/-- Build and place the original reused forward with its own actual execution history. -/
def forwardProgram := Window.suffixProgram capacity
  (Inversion.Reuse.forward (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial)

/-- This is the original fresh reused backward, not reversal of an already returned path. -/
def backwardProgram := Window.suffixProgram capacity
  (Inversion.Reuse.backward (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial)

/-- Selected Horner and its complete inactive copy are fixed before any Store is supplied. -/
def saveProgram (kind : Kind) := Window.suffixProgram capacity
  (Save.Sparse.Selected.program params physical.within physical.odd
    (physical.selector kind) (physical.selector_save_outside kind))

/-- The actual native recomputation uses the existing X and saved A under E or N. -/
def phaseProgram (kind : Kind) := Phase.Window.compute params physical.within physical.odd
  (physical.selector kind).bit (physical.selector_phase_outside kind)

/-- Fixed native reverse of that exact quantum recomputation. -/
def phaseReverseProgram (kind : Kind) :=
  (physical.phaseProgram kind).dagger (AlgorithmGate.oracleFreeAdjoints .empty)

/-- Actual native placement, retaining every original system of the complete physical bank. -/
def native (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    Circuit (Control.model services) ctx ctx false :=
  MeasuredUncompute.Recompute.Hybrid.Native.native
    (encoding := Window.encoding capacity) (QubitLayout.canonical _) physical.sameWires program

/-- Every arithmetic child is a concrete original native program on the same fixed bank. -/
def children : FixedChildren ctx services false where
  normalForward := physical.native physical.normalProgram
  reusedForward := physical.native physical.forwardProgram
  reusedBackward := physical.native physical.backwardProgram
  save := fun kind => physical.native (physical.saveProgram kind)
  phaseForward := fun kind => physical.native (physical.phaseProgram kind)
  phaseReverse := fun kind => physical.native (physical.phaseReverseProgram kind)

/-- One actual invocation of the common save/reset/fresh-reverse/phase/swap chronology. -/
def code (kind : Kind) : Circuit (Control.model services) ctx ctx false :=
  Call.code physical.frame physical.children physical.stream physical.width
    physical.widthBound kind

end Parameters

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
