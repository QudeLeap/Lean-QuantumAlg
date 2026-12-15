/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Values

/-!
# Real fresh allocation protects the runtime curve coefficient

Every separation of the original a-word follows from the actual allocated
cells and their caller transport. This gives the closed raw finite doubling
body value without introducing a caller a-separation, canonical-input, prime
modulus or curve-certificate premise. The real p guard remains the input
Store guard; later guards follow from the actual chronological writes.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

private lemma allocated_curveA_separated {outer : RuntimeCtx kind}
    (curveA : CInputRef outer (.unsignedWord width))
    (cells : Cells ctx (doublingShapes width)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) :
    ∀ key ∈ (doublingScratch cells).keys,
      key ∉ (transport.liftInput curveA).storageKeys := by
  intro key member
  rw [Add.Native.doublingScratch_keys] at member
  exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
    (List.mem_reverse.mp member) curveA

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {outer inner : RuntimeCtx model.kind}

/-- Actual prefix allocation supplies every original-input separation, including the a-word. -/
lemma allocatedDoublingBodyStep_values (spec : ModulusSpec width)
    (modulus : CWriteRef outer (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef outer (.unsignedWord width))
    (output : CWriteRef outer (PointShape width))
    (cells : Cells inner (doublingShapes width)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (store : Store inner) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead (transport.liftWrite modulus))).toNat =
      spec.modulus) :
    let values := doublingValues spec (store.read (transport.liftInput curveA))
      (store.read (transport.liftInput pointX)) (store.read (transport.liftInput pointY))
    (doublingBodyStep (model := model) (environment := environment) spec
      (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput pointX)
      (transport.liftInput pointY) (doublingScratch cells) (transport.liftWrite output)
      (store, hidden)).1.1 =
        (Add.Native.doublingArithmeticStore (doublingScratch cells) values store).write
          (transport.liftWrite output) (Add.Native.affineOutputValue spec
            (store.read (transport.liftInput pointX)) (store.read (transport.liftInput pointX))
            (store.read (transport.liftInput pointY)) values.numerator values.denominator) := by
  exact (doublingBodyStep_store (model := model) (environment := environment) spec
    (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput pointX)
    (transport.liftInput pointY) (doublingScratch cells) (transport.liftWrite output)
    store hidden represents).trans (doublingBodyStore_values spec (transport.liftInput curveA)
      (transport.liftInput pointX) (transport.liftInput pointY) (doublingScratch cells)
      (transport.liftWrite output)
      (Add.Native.doublingScratch_separation pointX pointY cells distinct transport separated)
      (allocated_curveA_separated curveA cells transport separated) store)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
