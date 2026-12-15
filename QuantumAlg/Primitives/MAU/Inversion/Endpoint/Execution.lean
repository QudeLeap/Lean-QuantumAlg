/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Borrowed.Preservation
import all QuantumAlg.Primitives.MAU.Inversion.Basic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Agreement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Specification
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Target
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.State
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Runtime.Resources

/-!
# Complete native modular-add inversion on the original unit domain

The actual fixed preparation and shared-EEA compute, modular accumulation,
and complete inverse realize the original arbitrary-target data action.
The supplied flag and every auxiliary remain physically live and counted.
Complete supported mixed states and arbitrary external references are
covered, including the modulus-one branch after actual preparation.
-/

namespace QuantumAlg.MAU.Inversion

noncomputable section

open SharedEEA

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Original input, arbitrary target, and supplied flag on their actual wire identities. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .quantum :=
  AccumulateRuntime.before width

/-- Every original data bit and every fixed source auxiliary remain in the complete output. -/
@[reducible] public def outputContext (width : Nat) : RuntimeCtx .quantum :=
  AccumulateRuntime.after width

/-- Canonical binary encoding of every original modular-inversion datum, including either flag. -/
def inputData (modulus : Nat) (modulusPositive : 0 < modulus) (value : Data modulus) :
    (inputContext modulus.size).register.Index :=
  (AccumulateRuntime.inputBasisEquiv modulus.size).symm
    (Accumulate.residueWord modulus modulusPositive value.input,
      Accumulate.residueWord modulus modulusPositive value.target, value.flag)

/-- Original data internally satisfy the complete local input domain, including modulus one. -/
lemma modularInversion_inputData_admissible (modulus : Nat)
    (modulusPositive : 0 < modulus) (value : Data modulus) :
    AccumulateSpecification.admissible modulus
      (AccumulateRuntime.inputBasisEquiv modulus.size
        (inputData modulus modulusPositive value)) := by
  let : NeZero modulus := ⟨Nat.ne_of_gt modulusPositive⟩
  rw [inputData, Equiv.apply_symm_apply]
  exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime value.input, ZMod.val_lt _⟩

/-- The independent target is exactly the original modular-add data operation for every datum. -/
lemma modularInversion_inputData_target (modulus : Nat)
    (modulusPositive : 0 < modulus) (value : Data modulus) :
    AccumulateTarget.inputPermutation modulus modulusPositive
        (inputData modulus modulusPositive value) =
      inputData modulus modulusPositive value.addInverseIntoTarget := by
  let : NeZero modulus := ⟨Nat.ne_of_gt modulusPositive⟩
  have fields := AccumulateSpecification.accumulateSpecification_valid modulus modulusPositive
    (Accumulate.residueWord modulus modulusPositive value.input,
      Accumulate.residueWord modulus modulusPositive value.target, value.flag) (ZMod.val_lt _)
  apply (AccumulateRuntime.inputBasisEquiv modulus.size).injective
  rw [AccumulateTarget.accumulateTarget_input_read]
  simp only [inputData, Equiv.apply_symm_apply]
  apply Prod.ext
  · exact fields.1
  · apply Prod.ext
    · apply Fin.ext
      exact fields.2.1.trans (congrArg Fin.val
        (Accumulate.accumulateOutput_unit modulus modulusPositive value.input value.target))
    · exact fields.2.2

/-- Execute the one actual prepared modular-add inverse and manifest every surviving system. -/
public def algorithm (modulus : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (inputContext modulus.size) (outputContext modulus.size) .unit where
  run :=
    { code := AccumulateRuntime.code modulus
      output := Output.all (outputContext modulus.size) .unit }

end

end QuantumAlg.MAU.Inversion
