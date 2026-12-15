/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Scratch

/-!
# The common measured call with every runtime arithmetic child instantiated

The three actual scoped EEA programs, native runtime save, and fixed quantum
recomputation pair use one complete physical bank. The original Window lives
at its literal suffix positions. Remaining arguments name actual input and
measurement storage and owned physical positions; no arithmetic body callback,
loaded-value witness or clean-work certificate constructs this program.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime

noncomputable section

open Execution EncodedBit

variable (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)

/-- The original Window occupies the true suffix behind the independent arithmetic workspace. -/
def windowPlacement : Control.Placement (w + 1) ctx where
  position :=
    { toFun := fun index => positionsOfEqualWires
        (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (Fin.natAdd (RuntimeWorkspace.encoding w).width index)
      inj' := by
        intro first second same
        have positions := (positionsOfEqualWires
          (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
          ctx.quantumLayout sameWires).injective same
        exact Fin.natAdd_injective _ _ positions }
  dimensions := by
    intro index
    exact (congrArg QuantumWire.dimension (wireAtCorrespondingPosition
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires (Fin.natAdd (RuntimeWorkspace.encoding w).width index))).symm

variable (bank : OwnedBank ctx) (positions : Fin (w + 1) ↪ Fin bank.count)
  (placement : ∀ index,
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wire
        ((word w .numerator).bit index).wire = bank.layout.wire (positions index))
  (results : Reset.Storage.ResultFrame ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- The common reset, save and correction see these exact same complete words and controls. -/
def layout : Layout (RuntimeBank.prefixEncoding w) (w + 1) ctx where
  physical := QubitLayout.canonical _
  sameWires := sameWires
  window := windowPlacement w sameWires
  words := word w
  wordPosition := by intro port index; rfl
  selector := control w
  selectorPosition := by
    intro kind
    change positionsOfEqualWires
        (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires
        (Fin.natAdd (RuntimeWorkspace.encoding w).width
          (Window.pointBit (w + 1) (selector w kind).bit).wire) = _
    rw [selector_window]
    rfl
  selectorSaved := control_saved_ne w
  bank := bank
  resultPositions := positions
  resultPlacement := placement
  results := results
  phaseScratch := scratch

variable (source : CInputRef ctx (.unsignedWord (w + 1)))

/-- All backend children are concrete programs fixed by capacity, references and physical wires. -/
def children : FixedChildren ctx services where
  normalForward := Inversion.Runtime.Whole.Scope.Scratch.code
    .normal false sameWires source
  reusedForward := Inversion.Runtime.Whole.Scope.Scratch.code
    .reuse false sameWires source
  reusedBackward := Inversion.Runtime.Whole.Scope.Scratch.code
    .reuse true sameWires source
  save := saveChild w sameWires
  phaseForward := fun kind => phaseChild w sameWires kind false
  phaseReverse := fun kind => phaseChild w sameWires kind true

/-- The complete shared measured chronology, with no remaining arbitrary arithmetic children. -/
def code (stream : Fin 2) (windowWidth : Nat) (bounded : windowWidth ≤ 15) (kind : Kind) :
    Circuit (Control.model services) ctx ctx true :=
  Call.code (layout w sameWires bank positions placement results scratch)
    (children w sameWires source) stream windowWidth bounded kind

/-- The common phase is precisely the existing paid full-mask correction with our native stages. -/
lemma phase_eq_correction (kind : Kind) :
    Call.phase (layout w sameWires bank positions placement results scratch)
        (children (services := services) w sameWires source) kind =
      correction w sameWires (.storage results.mask.toCStorageRef) scratch kind := rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
