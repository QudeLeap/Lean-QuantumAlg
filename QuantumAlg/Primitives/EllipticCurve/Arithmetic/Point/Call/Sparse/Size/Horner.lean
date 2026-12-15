/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.NegativeCopy.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size

/-! # Static costs of the placed Horner save, phase recomputation and adjoint -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse

namespace Parameters

noncomputable section

open Execution EncodedBit

/-- The first multiplication digit needs no doubling. The other digits pay for both children. -/
def productSize (params : Arithmetic.Sparse.Parameters)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1) : Nat :=
  let selected := Arithmetic.Sparse.Horner.selectedSize params
  let double := Arithmetic.Sparse.Horner.doubledSize params odd
  1 + Arithmetic.Sparse.width params +
    (selected + (Arithmetic.Sparse.width params - 1) * (1 + double + selected))

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {parameters : Arithmetic.Sparse.Parameters}

private lemma placed_horner_size
    (within : Arithmetic.Sparse.width parameters ≤ capacity) (ports : PortAssignment)
    (odd : Arithmetic.Sparse.modulus parameters % 2 = 1)
    (outer : EncodedBit (Placement.restEncoding within ports))
    (choice : Native.SparseClean.Multiplier) :
    (Native.SparseClean.program parameters within ports odd outer choice).size =
      (1 + productSize parameters odd) := by
  let body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Placement.arithmeticEncoding within ports).width).toQuantum :=
    Arithmetic.Sparse.Horner.cleanProgram parameters odd
      (Native.SparseClean.savedEncoding parameters within ports)
      (Native.SparseClean.quantumMultiplier parameters within ports choice)
      (Native.SparseClean.outerBit parameters within ports outer)
      (Native.SparseClean.outer_multiplier_ne parameters within ports outer choice)
  have source : body.size = productSize parameters odd :=
    Arithmetic.Sparse.Horner.cleanProgram_size parameters odd _ _ _ _
  calc
    _ = 1 + body.size := FullPlacement.place_size (Placement.layout within ports) body
    _ = (1 + productSize parameters odd) := congrArg (fun size : Nat => 1 + size) source

private lemma inactive_size (selector : Save.Inactive.Selected.Selector capacity) :
    (Save.Inactive.Selected.program selector).size = 2 * capacity + 5 := by
  rw [Save.Inactive.Selected.program, Word.NegativeCopy.program,
    GateSpec.gateSpec_programList_size, Word.NegativeCopy.gates_length]
  omega

private lemma save_size (within : Arithmetic.Sparse.width parameters ≤ capacity)
    (odd : Arithmetic.Sparse.modulus parameters % 2 = 1)
    (selector : Save.Inactive.Selected.Selector capacity)
    (outside : selector.bit.wire ∉ Set.range
      (Placement.subsystem within Save.Sparse.Selected.ports).wires) :
    (Save.Sparse.Selected.program parameters within odd selector outside).size =
      productSize parameters odd + 7 + 2 * capacity := by
  let horner := Save.Sparse.Selected.horner parameters within odd selector outside
  let inactive := Save.Inactive.Selected.program selector
  have hornerSize : horner.size = (1 + productSize parameters odd) :=
    placed_horner_size within Save.Sparse.Selected.ports odd
      (Save.Sparse.Selected.savedControl within selector outside) .retained
  have copySize : inactive.size = 2 * capacity + 5 := inactive_size selector
  calc
    _ = 1 + horner.size + inactive.size := UnitaryCircuit.unitaryCircuit_seq_size horner inactive
    _ = _ := by omega

variable (physical : Sparse.Parameters parameters capacity ctx)

/-- The native save includes the selected Horner tree and the complete inactive copy. -/
lemma selected_save_size (kind : Kind) :
    (physical.native (services := services) (physical.saveProgram kind)).size =
      productSize parameters physical.odd + 10 + 2 * capacity := by
  let source := Save.Sparse.Selected.program parameters physical.within physical.odd
    (physical.selector kind) (physical.selector_save_outside kind)
  have sourceSize : source.size = productSize parameters physical.odd + 7 + 2 * capacity :=
    save_size physical.within physical.odd (physical.selector kind)
      (physical.selector_save_outside kind)
  calc
    _ = 2 + (physical.saveProgram kind).size := physical.native_size _
    _ = 2 + (1 + source.size) := congrArg (fun size : Nat => 2 + size) (window_size source)
    _ = _ := by omega

private lemma phaseProgram_size (kind : Kind) :
    (physical.phaseProgram kind).size = 1 + (1 + productSize parameters physical.odd) := by
  let physicalBit := (physical.selector kind).bit
  let source := Phase.Sparse.compute parameters physical.within physical.odd physicalBit
    (physical.selector_phase_outside kind)
  have sourceSize : source.size = 1 + productSize parameters physical.odd :=
    placed_horner_size physical.within Phase.Sparse.ports physical.odd
      (Phase.Sparse.savedControl physical.within physicalBit (physical.selector_phase_outside kind))
      .retained
  calc
    _ = 1 + source.size := window_size source
    _ = _ := congrArg (fun size : Nat => 1 + size) sourceSize

/-- The native phase forward stores the exact original selected recomputation. -/
lemma selected_phase_size (kind : Kind) :
    (physical.native (services := services) (physical.phaseProgram kind)).size =
      productSize parameters physical.odd + 4 := by
  rw [native_size, phaseProgram_size]
  omega

/-- The reverse phase child counts the actual generated native adjoint and its placement. -/
lemma selected_phase_reverse_size_le (kind : Kind) :
    (physical.native (services := services) (physical.phaseReverseProgram kind)).size ≤
      2 * productSize parameters physical.odd + 5 := by
  rw [native_size, phaseReverseProgram]
  have actual := AlgorithmGate.oracleFreeAdjoints_size_le .empty (physical.phaseProgram kind)
  rw [phaseProgram_size] at actual
  omega

end

end Parameters

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
