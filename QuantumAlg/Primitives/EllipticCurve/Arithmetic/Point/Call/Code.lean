/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Code
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-!
# Shared measured division and multiplication calls

The real Window controls, full-capacity numerator reset, stored-mask hybrid
correction and unconditional numerical swap execute in one complete ambient.
Fixed arithmetic children retain their real classical scopes and histories.
The allocation permission permits those scopes; native children use the same
instruction language without acquiring any storage merely from that permission.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution EncodedBit

/-- The two arithmetic chronologies use different existing coherent selectors. -/
inductive Kind where
  | division
  | multiplication
  deriving DecidableEq

/-- Division uses the actual enable bit; multiplication keeps the genuine normal bit. -/
def windowSelector (capacity : Nat) : Kind → EncodedBit (Window.encoding capacity)
  | .division => Window.Enable.outputBit capacity
  | .multiplication => Window.pointBit capacity (Frame.normalBit capacity)

/-- Complete ambient placement and actual storage for one measured arithmetic call. -/
structure Layout {Data : Type} (encoding : BinaryLabelEncoding Data)
    (capacity : Nat) (ctx : RuntimeCtx .quantum) where
  /-- Physical layout of the complete ambient encoding, including every backend system. -/
  physical : QubitLayout encoding.width
  /-- Equality of complete actual wire records, beyond equality of their lengths. -/
  sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires
  /-- The original Window systems inside that potentially larger ambient. -/
  window : Control.Placement capacity ctx
  /-- Full-capacity semantic words in the complete ambient encoding. -/
  words : WordPort → EncodedBit.Word encoding capacity
  /-- Each ambient word bit occupies its corresponding original Window position. -/
  wordPosition : ∀ port index,
    positionsOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        ((words port).bit index).wire =
      window.position (Window.pointBit capacity (port.bit capacity index)).wire
  /-- The actual ambient E or N lens for the selected arithmetic chronology. -/
  selector : Kind → EncodedBit encoding
  /-- The selector retains its original physical Window position. -/
  selectorPosition : ∀ kind,
    positionsOfEqualWires physical.toQuantum ctx.quantumLayout sameWires (selector kind).wire =
      window.position (windowSelector capacity kind).wire
  /-- Every phase-control system is physically separate from the complete saved word. -/
  selectorSaved : ∀ kind index, (selector kind).wire ≠ ((words .work1).bit index).wire
  /-- Existing ownership of the bank containing the actual numerator word. -/
  bank : OwnedBank ctx
  /-- Actual numerator positions in that existing owned entry. -/
  resultPositions : Fin capacity ↪ Fin bank.count
  /-- The owned target and the ambient measured numerator are the same physical word. -/
  resultPlacement : ∀ index,
    physical.toQuantum.wire ((words .numerator).bit index).wire =
      bank.layout.wire (resultPositions index)
  /-- This reset's complete outcome cells and paid full-capacity packed mask. -/
  results : Reset.Storage.ResultFrame ctx capacity
  /-- Existing Boolean storage used by the actual paid phase-copy and clear schedule. -/
  phaseScratch : CWriteRef ctx .bit

/-- Fixed backend programs for this actual ambient, including each fresh reverse execution. -/
structure FixedChildren (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel)
    (allowAllocation : Bool := true) where
  /-- The normal-modulus forward EEA child on the actual ambient. -/
  normalForward : Circuit (Control.model services) ctx ctx allowAllocation
  /-- The reused-modulus forward EEA child, with its real work scopes. -/
  reusedForward : Circuit (Control.model services) ctx ctx allowAllocation
  /-- An independently executed reused-modulus reverse EEA child. -/
  reusedBackward : Circuit (Control.model services) ctx ctx allowAllocation
  /-- The complete E- or N-selected save, including its inactive-copy behavior. -/
  save : Kind → Circuit (Control.model services) ctx ctx allowAllocation
  /-- The fixed selected recomputation that precedes the real full-mask phase schedule. -/
  phaseForward : Kind → Circuit (Control.model services) ctx ctx allowAllocation
  /-- The fixed fresh reverse that precedes the real inactive full-mask correction. -/
  phaseReverse : Kind → Circuit (Control.model services) ctx ctx allowAllocation

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}
  (layout : Layout encoding capacity ctx)
  (children : FixedChildren ctx services allowAllocation)

/-- Actual Window positions make every ambient payload word physically injective. -/
lemma wordDistinct (port : WordPort) :
    Function.Injective fun index => ((layout.words port).bit index).wire := by
  intro first second same
  have placed := congrArg
    (positionsOfEqualWires layout.physical.toQuantum ctx.quantumLayout layout.sameWires) same
  rw [layout.wordPosition, layout.wordPosition] at placed
  have windowSame := layout.window.position.injective placed
  apply WordPort.bit_index_injective capacity port
  apply Fin.ext
  have values := congrArg Fin.val windowSame
  simpa only [Window.pointBit_wire] using values

/-- The same complete numerator is measured and corrected through its actual owned positions. -/
def reset (allowAllocation : Bool := true) :
    Circuit (Control.model services) ctx ctx allowAllocation :=
  .embed (ContextEmbedding.identity ctx)
    (layout.results.ownedReset (oracles := .empty) (services := services)
      layout.bank layout.physical layout.sameWires (layout.words .numerator)
      (wordDistinct layout .numerator) layout.resultPositions layout.resultPlacement)

/-- The full stored reset mask drives both real feedback schedules and both fixed compute stages. -/
def phase (kind : Kind) : Circuit (Control.model services) ctx ctx allowAllocation :=
  MeasuredUncompute.Recompute.Hybrid.code layout.physical layout.sameWires
    (layout.words .numerator) (layout.selector kind) (layout.words .work1)
    (layout.selectorSaved kind) (.storage layout.results.mask.toCStorageRef) layout.phaseScratch
    (children.phaseForward kind) (children.phaseReverse kind)

/-- All complete A/Y bits exchange in the actual three parallel layers at their Window positions. -/
def swap (allowAllocation : Bool := true) :
    Circuit (Control.model services) ctx ctx allowAllocation :=
  Control.native capacity layout.window (Swap.windowProgram capacity)

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

/-- The selected EEA child remains between the actual native control transfers. -/
def controlled (mode : Control.Mode)
    (body : Circuit (Control.model services) ctx ctx allowAllocation) :
    Circuit (Control.model services) ctx ctx allowAllocation :=
  Control.code capacity stream width bounded layout.window mode body

/-- Division first computes the inverse under temporary N; multiplication saves original X. -/
def beforeReset : Kind → Circuit (Control.model services) ctx ctx allowAllocation
  | .division =>
      (controlled layout stream width bounded .temporary children.normalForward).seq
        (children.save .division)
  | .multiplication => children.save .multiplication

/-- The independently fixed reverse and the full-mask phase retain the original division order. -/
def divisionTail : Circuit (Control.model services) ctx ctx allowAllocation :=
  (controlled layout stream width bounded .temporary children.reusedBackward).seq
    ((phase layout children .division).seq
      (swap (services := services) layout
        (allowAllocation := allowAllocation)))

/-- Genuine N surrounds both reused EEA stages, with the actual full-mask phase in between. -/
def multiplicationTail : Circuit (Control.model services) ctx ctx allowAllocation :=
  (controlled layout stream width bounded .normal children.reusedForward).seq
    ((phase layout children .multiplication).seq
      ((controlled layout stream width bounded .normal children.reusedBackward).seq
        (swap (services := services) layout
        (allowAllocation := allowAllocation))))

/-- Select only the fixed arithmetic chronology, independently of the runtime Store. -/
def tail : Kind → Circuit (Control.model services) ctx ctx allowAllocation
  | .division => divisionTail layout children stream width bounded
  | .multiplication => multiplicationTail layout children stream width bounded

/-- Actual fixed division or multiplication, including all measured outcomes and paid feedback. -/
def code (kind : Kind) : Circuit (Control.model services) ctx ctx allowAllocation :=
  (beforeReset layout children stream width bounded kind).seq
    ((reset (services := services) layout (allowAllocation := allowAllocation)).seq
      (tail layout children stream width bounded kind))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
