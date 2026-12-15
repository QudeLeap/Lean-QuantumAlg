/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Program
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail
import all QuantumAlg.Core.Execution.Instrument.Sequence

/-! # Actual complete semiclassical stage record

The constructor consumes actual caller references; arithmetic interpretations do not select code.
The original physical bank and chronological records remain present [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime
open NormalizedVector ClassicalRoutines.Modular
attribute [local instance] Classical.decEq
open scoped BigOperators
variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- Read an existing packed actual matrix with its own finite witness scoped to the projection. -/
private def packedOperator {ctx : RuntimeCtx .quantum} (code : Circuit model ctx ctx)
    (environment : model.Environment) (chosen : RecordedInstrument.Packed code environment)
    (original : Store ctx × model.HiddenState) (outcome : chosen.1) :
    HilbertOperator ctx.register :=
  @RecordedInstrument.operator AlgorithmGate.model .empty ctx BitWord.model .empty
    code chosen.1 chosen.2.1 environment chosen.2.2 original outcome

/-- The packed matrix view is exactly the existing Core field with the genuine finite witness. -/
private lemma packedOperator_eq {ctx : RuntimeCtx .quantum} (code : Circuit model ctx ctx)
    (environment : model.Environment) (chosen : RecordedInstrument.Packed code environment)
    (original : Store ctx × model.HiddenState) (outcome : chosen.1) :
    packedOperator code environment chosen original outcome =
      (letI : Fintype chosen.1 := chosen.2.1
       chosen.2.2.operator original outcome) := by rfl

/-- Read the actual returned Path without replacing the original record or its context. -/
private def packedPath {ctx : RuntimeCtx .quantum} (code : Circuit model ctx ctx)
    (environment : model.Environment) (chosen : RecordedInstrument.Packed code environment)
    (original : Store ctx × model.HiddenState) (outcome : chosen.1) : code.Path :=
  (@RecordedInstrument.record AlgorithmGate.model .empty ctx BitWord.model .empty
    code chosen.1 chosen.2.1 environment chosen.2.2 original outcome).2

/-- The packed Path view is the original complete record's exact Path component. -/
private lemma packedPath_eq {ctx : RuntimeCtx .quantum} (code : Circuit model ctx ctx)
    (environment : model.Environment) (chosen : RecordedInstrument.Packed code environment)
    (original : Store ctx × model.HiddenState) (outcome : chosen.1) :
    packedPath code environment chosen original outcome =
      (letI : Fintype chosen.1 := chosen.2.1
       (chosen.2.2.record original outcome).2) := by rfl

def headInstrument (environment : model.Environment) :
    Instrument (headCode caller noQuantum m ell width) Unit environment where
  record store _ := (store, ())
  operator _ _ := ((single caller noQuantum m ell width Gate.HOp).matrix environment.quantum :
    HilbertOperator (StageCtx caller noQuantum m ell width).register)
  blocks := by
    intro Reference History _ state result
    have actual := stageHadamard_block_matrix caller noQuantum m ell width
      environment Reference state result
    refine actual.trans ?_
    simp only [Fintype.sum_unique, Scope.lift_unitary]
    apply Finset.sum_congr rfl
    intro original _
    exact Execution.ite_decisions _ _ _ _

def localReset (environment : model.Environment)
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension) :
    HilbertOperator (StageCtx caller noQuantum m ell width).register :=
  (QuditShift.operator (StageCtx caller noQuantum m ell width).quantumLayout
    (control caller noQuantum m ell width) (-outcome) :
      HilbertOperator (StageCtx caller noQuantum m ell width).register) *
    ZMeasurement.projector
      (fun (basis : (StageCtx caller noQuantum m ell width).quantumLayout.register.Index) =>
        basis (control caller noQuantum m ell width)) outcome *
    ((MeasuredUncompute.hadamard (control caller noQuantum m ell width)
      (control_qubit caller noQuantum m ell width)).matrix environment.quantum :
        HilbertOperator (StageCtx caller noQuantum m ell width).register)

def tailOperator (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment)
    (store : Store (StageCtx caller noQuantum m ell width))
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension) :
    HilbertOperator (StageCtx caller noQuantum m ell width).register :=
  localReset caller noQuantum m ell width environment outcome *
    (feedbackAction caller noQuantum m ell width environment.quantum inverse outputs position
      position.val le_rfl store : HilbertOperator (StageCtx caller noQuantum m ell width).register)

lemma tail_reference (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment) (Reference : Register)
    (store : Store (StageCtx caller noQuantum m ell width))
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension) :
    referenceLift Reference
      (tailOperator caller noQuantum m ell width inverse outputs position environment store
        outcome) =
      stageTailKraus caller noQuantum m ell width inverse outputs position environment
        Reference store outcome := by
  rw [tailOperator, Execution.referenceLift_mul, localReset, Execution.referenceLift_mul,
    Execution.referenceLift_mul, Scope.lift_unitary, Scope.lift_projector, Scope.lift_unitary,
    Scope.lift_unitary]
  rfl

def tailInstrument (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment) :
    Instrument (stageTail caller noQuantum m ell width inverse outputs position)
      (Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
        (control caller noQuantum m ell width)).dimension) environment where
  record := stageTailRecord caller noQuantum m ell width inverse outputs position
  operator := tailOperator caller noQuantum m ell width inverse outputs position environment
  blocks := by
    intro Reference History _ state result
    have actual := stageTail_block_matrix caller noQuantum m ell width inverse outputs position
      environment Reference state result
    refine actual.trans ?_
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro outcome _
    rw [← tail_reference caller noQuantum m ell width inverse outputs position environment
      Reference original.1 outcome]

def actual (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) :
    RecordedInstrument.Packed
      (program caller noQuantum m ell width inverse outputs base modulus position) environment :=
  let child := Power.actual (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) position.rev.val
    environment (frame width) base modulus
  let : Fintype child.1 := child.2.1
  (((headInstrument caller noQuantum m ell width environment).embedIdentity.recorded).seq
    (child.2.2.seq
      ((tailInstrument caller noQuantum m ell width inverse outputs position
        environment).embedIdentity.recorded))).pack


end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
