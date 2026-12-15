/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member.Reference
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member.Seed
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Core.Execution.Measurement.Fibers
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Member.Parent.Kernel
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing.Parent
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Round.Parent.Kernel
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Selection.InputFiber
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # The original conditional Fourier kernel of the literal RSA member -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model resultBits)
open ShortDLP.CompiledMAU.Recycling.Measured
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N count : Nat)

private def parentParameter (batch : Fin count) :
    CInputRef (frame base N count) (Circuit.ProductTag.Parameter (modulusBits N)) := by
  let original : CInputRef (frame base N count) (ParameterShape N) :=
    ClassicalRoutines.FirstAccepted.cellRead
      (Recycling.ClassicalFrame.parameterRef base N count batch)
  exact original

/-- The actual lifted parameter reads exactly the old complete parent parameter. -/
private lemma parameter_read (batch : Fin count) (store : Store (bank base noQuantum N count)) :
    (parentProjection base noQuantum N count store).read (parentParameter base N count batch) =
      store.read (storedParameter base noQuantum N count batch) := by
  let scope := transport base noQuantum N count
  let cell := Recycling.ClassicalFrame.parameterRef base N count batch
  have reads := (scope.workspaceTransport_restrict_readsAs
    store (parentParameter base N count batch)).symm
  exact reads.trans (congrArg
    (fun operand : CInputRef (bank base noQuantum N count) (ParameterShape N) =>
      store.read operand) (scope.liftWrite_input cell))

/-- The original parent-store/reference kernel applies to the actual literal measured round. -/
lemma parent_reference_kernel (input : Input N) [NeZero (modulusWord N).toNat]
    (batch : Fin count) (index : Fin membersPerBatch)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (bank base noQuantum N count) Reference (model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (weight : Store (frame base N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((code base noQuantum N count input batch index).execute environment Reference state)
      (fun entry _ => weight (parentProjection base noQuantum N count entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => Round.parentReferenceKernel (frame base N count)
          (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (parentParameter base N count batch)
          (modulusWord N) (parameterGenerator N) (parameterTargetWord N)
          (Recycling.ClassicalFrame.packedRef base N count batch index) weight
          (parentProjection base noQuantum N count entry.1)) left right := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let modulus := modulusWord N
  let parent := frame base N count
  let free := frameNoQuantum base noQuantum N count
  let parameter := storedParameter base noQuantum N count batch
  let destination := Recycling.ClassicalFrame.packedRef base N count batch index
  let parentWeight (stored : Store parent)
      (outcome : CShape.Value (.fixedVector (resultBits m ell) (.finite 2))) : ℂ :=
    weight (stored.write destination (Packing.packedReadoutValue m ell outcome))
  let sourceWeight (original : Store (bank base noQuantum N count) × (model.HiddenState × Unit))
      (readout : MemberReadouts m ell) (raw : Raw N) :=
    let frequency := measuredMemberFrequencies m ell readout
    parentWeight (parentProjection base noQuantum N count original.1)
      (memberReadoutValue m ell readout) *
        (memberFourierWeight m ell width modulus (parameterGenerator N raw)
          (parameterTargetWord N raw) frequency.1 frequency.2 : ℂ)
  let originalEntry (original : Store (bank base noQuantum N count) × (model.HiddenState × Unit)) :=
    (state.filterClassical (fun entry => entry.1 = original.1)).referenceMarginal.matrix left right
  have positive : 0 < modulus.toNat := by
    change 0 < (modulusWord N).toNat
    rw [measuredRSA_modulusWord_toNat]
    exact Nat.zero_lt_of_lt input.modulus_gt_one
  refine (member_reference_original base noQuantum N count input batch index environment Reference
    state weight left right).trans ?_
  calc
    _ = ∑ raw : Raw N,
        ∑ original : Store (bank base noQuantum N count) × (model.HiddenState × Unit),
          ∑ readout : MemberReadouts m ell, sourceWeight original readout raw *
            (if original.1.read parameter = raw then originalEntry original else 0) := by
      apply Finset.sum_congr rfl
      intro raw _
      let part := state.selectClassical (fun entry => entry.1.read parameter) raw
      let child := ShortDLP.CompiledMAU.Recycling.Measured.member parent free m ell width
        (measuredRSA_arithmeticBits_atLeastTwo input) modulus
        (parameterGenerator N raw) (parameterTargetWord N raw)
      have identity := Circuit.execute_identity_embed (allowAllocation := true)
        child environment Reference part
      have executed := congrArg (fun output => ExecutionState.referenceFiberSum output
        (fun entry _ => packedObservation base noQuantum N count batch index weight entry.1)
        left right) identity
      have conditional := InputFiber.measuredSelection_seeded parameter raw state _ seeded
      refine executed.trans ((member_parent_reference_kernel parent free m ell width
        modulus (measuredRSA_arithmeticBits_atLeastTwo input) (parameterGenerator N raw)
        (parameterTargetWord N raw) positive environment Reference part conditional
        parentWeight left right).trans ?_)
      apply Finset.sum_congr rfl
      intro original _
      apply Finset.sum_congr rfl
      intro readout _
      exact congrArg (fun value => sourceWeight original readout raw * value)
        (InputFiber.measuredSelection_reference_entry parameter raw state original.1 left right)
    _ = ∑ original : Store (bank base noQuantum N count) × (model.HiddenState × Unit),
        ∑ readout : MemberReadouts m ell,
          sourceWeight original readout (original.1.read parameter) * originalEntry original := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro original _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro readout _
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      let kernel := Round.parentReferenceKernel parent m ell width
        (parentParameter base N count batch) modulus
        (parameterGenerator N) (parameterTargetWord N) destination weight
      refine Eq.trans ?_ (measuredParent_referenceFiberSum parent free m ell width state
        kernel left right).symm
      apply Finset.sum_congr rfl
      intro original _
      change (∑ readout : MemberReadouts m ell,
        sourceWeight original readout (original.1.read parameter) * originalEntry original) =
          (∑ readout : MemberReadouts m ell,
            sourceWeight original readout
              ((parentProjection base noQuantum N count original.1).read
                (parentParameter base N count batch))) * originalEntry original
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro readout _
      exact congrArg (fun value => sourceWeight original readout value * originalEntry original)
        (parameter_read base noQuantum N count batch original.1).symm

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
