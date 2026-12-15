/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Fields

/-!
# Paid coordinate loading into the original once-prepared Window bank

The two actual coordinate sources are projections of the same returned raw
offset cell. Their targets are low field positions of the original owned
Window entry, beside the entire independent runtime workspace prefix.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Load

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The same Window entry remains owned beneath the one later workspace-prefix entry. -/
def windowBank : OwnedBank (context base w capacity baseCount empty) :=
  let initial := OwnedBank.prepared (classicalCtx base w capacity baseCount)
    (windowKey base w capacity baseCount) (Initialization.windowLayout w).toQuantum
    (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
    (Initialization.window_disjoint _ w (classicalEmpty base w capacity baseCount empty))
  initial.underEntries [.ownedLayout (prefixKey base w capacity baseCount empty)
    (RuntimeBank.Prepared.layout w)] rfl

/-- These are actual local positions inside that original owned Window, not a new bank. -/
def positions : Fin (w + w) ↪ Fin (windowBank base w capacity baseCount empty).count :=
  ⟨fun index => ((Window.Initialization.Fields.word (Nat.le_succ w)).bit index).wire,
    Window.Initialization.Fields.word_distinct (Nat.le_succ w)⟩

/-- The complete canonical interface and actual shifted Window have the same physical targets. -/
lemma placement (index : Fin (w + w)) :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wire
        ((Window.Initialization.Fields.prefixedWord (Nat.le_succ w)
          (RuntimeWorkspace.encoding w)).bit index).wire =
      (windowBank base w capacity baseCount empty).layout.wire
        (positions base w capacity baseCount empty index) := rfl

/-- The original offset's X cell is read structurally with its true field width. -/
def xRead : CInputRef (context base w capacity baseCount empty) (.unsignedWord w) :=
  .first (.second (offsetRead base w capacity baseCount empty))

/-- The original offset's Y cell is the other projection of that same returned record. -/
def yRead : CInputRef (context base w capacity baseCount empty) (.unsignedWord w) :=
  .second (.second (offsetRead base w capacity baseCount empty))

/-- Real paid copies and controlled X instructions load only the two coordinate fields. -/
def code (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) (context base w capacity baseCount empty)
      (context base w capacity baseCount empty) :=
  Gate.ClassicalMask.WordPair.code (windowBank base w capacity baseCount empty)
    (QubitLayout.canonical (prefixEncoding w).width)
    (Window.Initialization.Fields.prefixedWord (Nat.le_succ w) (RuntimeWorkspace.encoding w))
    (positions base w capacity baseCount empty) (placement base w capacity baseCount empty)
    (xRead base w capacity baseCount empty) (yRead base w capacity baseCount empty) services

end
end Factory.Prepared.Load
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
