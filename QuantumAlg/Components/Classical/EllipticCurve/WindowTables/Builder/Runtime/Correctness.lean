/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Record
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Final.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Record.Read.Other
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Table values in the actual runtime builder's supported output

The same full interpreter record determines every returned table word. Input
conditions are checked on positive original blocks, and protected reads refer
to those same blocks. Quantum correlations, service state and history are never
replaced by a separately initialized table state.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame

open Execution Modular.NativePower ClassicalAlgorithms.Modular ClassicalAlgorithms.EllipticCurve

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width window : Nat}
  (frame : TableFrame ctx width (2 ^ window))

/-- Every supported actual runtime output contains the five original canonical group values. -/
lemma runtimeCircuit_supported_tableValue (curve : CurveSpec width)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (point : Point curve) (order : Nat) (prime : order.Prime) (large : 3 < order)
    (original : addOrderOf point = order) (tableFits : 2 ^ window < order)
    (inputs : ∀ entry, 0 < (state.block entry).mass →
      entry.1.read (wordRead frame.modulus) = .unsignedWord curve.field.extendedWord ∧
      (entry.1.read frame.zero).toNat = 0 ∧ (entry.1.read frame.one).toNat = 1 ∧
      ((entry.1.read frame.curveA).toNat : ZMod curve.field.modulus) = curve.curve.a ∧
      CoordinateValue curve (entry.1.read frame.baseX) (entry.1.read frame.baseY) point)
    (returned)
    (positive : 0 < (((frame.runtimeCircuit (model := model)).execute
      environment Reference state).block returned).mass) :
    TableValue curve frame point returned.1 := by
  rw [frame.runtimeCircuit_execute curve.field environment Reference state] at positive
  obtain ⟨source, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  have supplied := inputs source supported
  have values := frame.circuitRecord_tableValue curve environment (source.1, source.2.1)
    point order prime large original tableFits supplied.1 supplied.2.1 supplied.2.2.1
    supplied.2.2.2.1 supplied.2.2.2.2
  rw [← same]
  exact values.2

/-- A protected output read comes from the same positive source of the actual full record. -/
lemma runtimeCircuit_supported_read (spec : ModulusSpec width)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    {shape : CShape} (observed : CInputRef ctx shape)
    (free : ∀ key ∈ frame.outputKeys, key ∉ observed.storageKeys)
    (returned)
    (positive : 0 < (((frame.runtimeCircuit (model := model)).execute
      environment Reference state).block returned).mass) :
    ∃ source, 0 < (state.block source).mass ∧
      returned.1.read observed = source.1.read observed := by
  rw [frame.runtimeCircuit_execute spec environment Reference state] at positive
  obtain ⟨source, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  refine ⟨source, supported, ?_⟩
  rw [← same]
  exact frame.circuitRecord_read_other spec environment observed free (source.1, source.2.1)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame
