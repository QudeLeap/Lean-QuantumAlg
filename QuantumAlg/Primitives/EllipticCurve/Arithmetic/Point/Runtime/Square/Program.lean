/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Gates
import all QuantumAlg.Components.Encoded.BitGates.Word.CopyValue

/-!
# A fixed runtime negative-square child on the original complete bank

The original Y word is copied into the existing auxiliary A payload. The
actual E-controlled runtime multiply-accumulate then runs in reverse before
the same copy is uncomputed. Its gate list depends only on capacity and the
physical ports. The modulus remains in the original paid runtime workspace.
The numerical and complete-label contracts are separate obligations.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Runtime.Square

noncomputable section

open EncodedBit GateSpec

/-- The original Y source, X accumulator and borrowed A multiplier are distinct words. -/
def words : RuntimeCoordinates.Ports where
  toFun index := if index.val = 0 then .numerator
    else if index.val = 1 then .work2 else .work1
  inj' := by
    intro left right same
    fin_cases left <;> fin_cases right <;> simp_all

private lemma copy_disjoint (w : Nat) (index : Fin (w + 1)) :
    ((Call.Runtime.word w .numerator).bit index).wire ≠
      ((Call.Runtime.word w .work1).bit index).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width +
    (Window.pointBit (w + 1) (WordPort.numerator.bit (w + 1) index)).wire.val =
      (RuntimeWorkspace.encoding w).width +
        (Window.pointBit (w + 1) (WordPort.work1.bit (w + 1) index)).wire.val at positions
  rw [Window.pointBit_wire, Window.pointBit_wire] at positions
  have sameFrame : (WordPort.numerator.bit (w + 1) index).wire =
      (WordPort.work1.bit (w + 1) index).wire :=
    Fin.ext (Nat.add_left_cancel positions)
  have ports : (WordPort.numerator, index) = (WordPort.work1, index) :=
    WordPort.bit_port_injective (w + 1) sameFrame
  have distinct := congrArg (fun pair : WordPort × Fin (w + 1) => pair.1) ports
  cases distinct

/-- The complete physical Y payload is copied without allocating another quantum register. -/
def copyGates (w : Nat) : List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  Word.xorIntoGates (Call.Runtime.word w .numerator) (Call.Runtime.word w .work1)
    (copy_disjoint w)

/-- Division denotes the existing E selector here; this child is the native MAC alone. -/
def gates (w : Nat) : List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  copyGates w ++ (Call.Runtime.productGates w words .division).reverse ++ (copyGates w).reverse

/-- Fixed syntax is independent of the stored modulus and of all quantum payload values. -/
def program (w : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty (gates w)

/-- The literal native list acts phase exactly on every complete original binary label. -/
lemma runtime_square_program_realizes (w : Nat)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (program w) environment
      (GateSpec.stepList (gates w)) :=
  GateSpec.realizesList (QubitLayout.canonical _) .empty (gates w) environment

/-- The event ledger belongs to precisely the same emitted program. -/
lemma runtime_square_program_events (w : Nat) :
    (program w).eventTrace = (gates w).map (GateSpec.event .empty) :=
  GateSpec.programList_eventTrace _ _ _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Runtime.Square
