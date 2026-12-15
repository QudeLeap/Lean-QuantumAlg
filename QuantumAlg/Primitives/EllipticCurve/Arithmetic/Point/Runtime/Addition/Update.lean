/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Workspace
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber

/-!
# Complete labels after active runtime modular addition

The sum changes only its complete target word. The source word,
every other point coordinate, and the entire arithmetic workspace retain
their input values. The mathematical word replacement below describes
the resulting label and does not supply an executable overwrite operation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit EncodedBit.WindowLookup

variable (w : Nat) (ports : PortAssignment)

/-- The point label is its input label with the complete target word substituted. -/
lemma canonical_loaded_point_update (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2 =
      resultSetConstant (⟨ports.target.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
        (ports.target.value
          (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2) point := by
  apply state_eq_of_get_eq (Frame.encoding_surjective (w + 1))
  intro observed
  by_cases target : ∃ index : Fin (w + 1),
      (ports.target.bit (w + 1) index).wire = observed.wire
  · obtain ⟨index, same⟩ := target
    rw [← EncodedBit.eq_of_wire_eq (ports.target.bit (w + 1) index) observed same]
    exact (WordPort.bit_get (w + 1) ports.target index _).trans
      (resultSetConstant_get
        (⟨ports.target.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
        (ports.target.bit_index_injective (w + 1))
        (ports.target.value
          (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2)
        point index).symm
  have outsideTarget : ∀ index : Fin (w + 1),
      (ports.target.bit (w + 1) index).wire ≠ observed.wire := by
    intro index same
    exact target ⟨index, same⟩
  rw [resultSetConstant_observed _ _ observed outsideTarget point]
  by_cases source : ∃ index : Fin (w + 1),
      (ports.source.bit (w + 1) index).wire = observed.wire
  · obtain ⟨index, same⟩ := source
    rw [← EncodedBit.eq_of_wire_eq (ports.source.bit (w + 1) index) observed same]
    simpa only [WordPort.bit_get] using
      congrArg (fun value : Fin (2 ^ (w + 1)) => value.val.testBit index.val)
        (canonical_loaded_source_word w ports spec point selected sourceBound targetBound)
  apply frameBit_preserved_of_operands w ports observed
  intro role index same
  fin_cases role
  · exact source ⟨Frame.Field.index (Nat.le_succ w) index, same⟩
  · exact outsideTarget (Frame.Field.index (Nat.le_succ w) index) same

/-- The full active label retains its workspace and every coordinate outside the target word. -/
lemma canonical_loaded_update (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point) =
      (RuntimeWorkspace.withModulus w spec.extendedWord,
        resultSetConstant
          (⟨ports.target.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
          (ports.target.value
            (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2) point) :=
  Prod.ext (canonical_loaded_workspace w ports spec point selected sourceBound targetBound)
    (canonical_loaded_point_update w ports spec point selected sourceBound targetBound)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
