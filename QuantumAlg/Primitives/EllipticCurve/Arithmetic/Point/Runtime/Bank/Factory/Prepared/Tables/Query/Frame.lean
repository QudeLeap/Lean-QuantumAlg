/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage.Scope
import all QuantumAlg.Core.Execution.Context.Bank
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Original owned Runtime ports under the actual table and feedback prefixes

The original prepared Window bank is retained beneath the real modulus
scratch, five arrays and later feedback allocation. All constructors contain
only physical references, placement and static sizes. Allocator freshness
supplies the original key separation internally, without a caller domain,
action, inverse, or quantum-state certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

open Execution ClassicalWorkspace EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The actual single modulus scratch is a prefix of the same prepared context. -/
def scratchPrefix : WorkspacePrefix (Factory.Prepared.context base w capacity baseCount empty)
    (Seed.scratchCtx base w capacity baseCount empty) :=
  (WorkspacePrefix.refl _).underWorkspace (Seed.scratchKey base w capacity baseCount empty)
    .bit (Factory.Prepared.context base w capacity baseCount empty).canonicalFreshKey_fresh

/-- The same original Window bank remains owned beneath the five actual arrays. -/
def windowBank (window : Nat) : OwnedBank (arrayContext base w capacity baseCount empty window) :=
  ((Load.windowBank base w capacity baseCount empty).underPrefix
    (scratchPrefix base w capacity baseCount empty)).underPrefix
      (Five.entryPrefix (Seed.scratchCtx base w capacity baseCount empty) w window)

/-- Every full numerator bit retains its original physical Window position. -/
def numeratorPositions (window : Nat) : Fin (w + 1) ↪
    Fin (windowBank base w capacity baseCount empty window).count :=
  ⟨fun index => (Window.pointBit (w + 1) (Frame.numeratorBit (w + 1) index)).wire, by
    intro first second same
    apply WordPort.bit_index_injective (w + 1) .numerator
    apply Fin.ext
    have values := congrArg (fun position : Fin (Window.encoding (w + 1)).width =>
      position.val) same
    simpa only [WordPort.bit, Window.pointBit_wire] using values⟩

/-- The original packed modulus input is retained in these same five arrays. -/
def modulusRead (input : CInputRef base (Input.shape w capacity)) (window : Nat) :
    CInputRef (arrayContext base w capacity baseCount empty window) (.unsignedWord (w + 1)) :=
  (Five.transport5 (Seed.scratchCtx base w capacity baseCount empty) w window).liftInput
    (Seed.scratchInput base w capacity baseCount empty
      (Seed.modulusRead base w capacity baseCount empty input))

/-- Actual differently shaped feedback destinations cannot share a physical storage key. -/
def resetResults {ctx : RuntimeCtx .quantum} {parityCount : Nat}
    (feedback : Window.Sampling.Storage.Frame ctx w (w + 1) parityCount) :
    Reset.Storage.ResultFrame ctx (w + 1) where
  output := feedback.output
  mask := feedback.resetMask
  outputDistinct := feedback.outputDistinct
  outsideMask := by
    intro index same
    have shapes := CStorageRef.storageRef_shape_eq_of_key
      (feedback.output index).toCStorageRef feedback.resetMask.toCStorageRef same
    cases shapes

/-- The full numerator retains its original physical target in the actual owned Window. -/
lemma numeratorPlacement (window : Nat) (index : Fin (w + 1)) :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wire
        ((Call.Runtime.word w .numerator).bit index).wire =
      (windowBank base w capacity baseCount empty window).layout.wire
        (numeratorPositions base w capacity baseCount empty window index) := rfl


/-- The actual allocator prefix retains these same original numerator positions. -/
def numeratorPositionsUnderPrefix {inner : RuntimeCtx .quantum}
    (extension : WorkspacePrefix (Seed.scratchCtx base w capacity baseCount empty) inner) :
    Fin (w + 1) ↪ Fin (((Load.windowBank base w capacity baseCount empty).underPrefix
      (scratchPrefix base w capacity baseCount empty)).underPrefix extension).count :=
  numeratorPositions base w capacity baseCount empty 0

/-- The corresponding actual allocator bank uses precisely the same physical numerator wires. -/
lemma numeratorPlacementUnderPrefix {inner : RuntimeCtx .quantum}
    (extension : WorkspacePrefix (Seed.scratchCtx base w capacity baseCount empty) inner)
    (index : Fin (w + 1)) :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wire
        ((Call.Runtime.word w .numerator).bit index).wire =
      (((Load.windowBank base w capacity baseCount empty).underPrefix
        (scratchPrefix base w capacity baseCount empty)).underPrefix extension).layout.wire
          (numeratorPositionsUnderPrefix base w capacity baseCount empty extension index) := rfl



end
end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
