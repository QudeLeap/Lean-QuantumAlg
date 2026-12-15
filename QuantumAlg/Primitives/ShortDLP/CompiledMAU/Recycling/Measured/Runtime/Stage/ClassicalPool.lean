/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped.Resources
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.ClassicalPool

/-! # Exact paid classical events of both actual measured feedback stages -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime
open NormalizedVector ClassicalRoutines.Modular
attribute [local instance] Classical.decEq
open scoped BigOperators
variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)


/-- Feedback selection and physical readout add no hidden classical-operation leaves. -/
lemma program_classicalLedger_le (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
      environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((program caller noQuantum m ell width inverse outputs base modulus position).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      Power.powerClassicalBudget (oracles := .empty) (services := .empty) width
        position.rev.val := by
  dsimp only
  let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
    environment
  let : Fintype chosen.1 := chosen.2.1
  intro original outcome
  let path := (chosen.2.2.record original outcome).2
  have paid := Power.power_actual_classicalLedger_le
    (ctx := StageCtx caller noQuantum m ell width)
    (Data := Physical.Registers width) (encoding := Physical.encoding width) (width := width)
    (oracles := .empty) (services := .empty)
    (Physical.qubits width) (context_wires caller noQuantum m ell width) (frame width)
    base modulus position.rev.val environment original outcome.2.1
  change Reduction.classicalLedger
    ((powerCode caller noQuantum m ell width base modulus position).eventTrace path.2.1) ≤ _ at paid
  rw [program_trace, Reduction.classicalLedger_append, Reduction.classicalLedger_append]
  have tail := Reduction.classicalLedger_zero _
    (stageTail_classical caller noQuantum m ell width inverse outputs position path.2.2)
  rw [tail, add_zero]
  exact (zero_add _).trans_le paid

section Placed

variable {inner : RuntimeCtx .quantum}
  (extension : ClassicalWorkspace.WorkspacePrefix (StageCtx caller noQuantum m ell width) inner)

private lemma placed_classicalLedger (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef inner (.unsignedWord width))
    (modulus : CInputRef inner (.unsignedWord (width + 1))) (position : Fin bits)
    (path : (programIn caller noQuantum m ell width extension inverse outputs base modulus
      position).Path) :
    Reduction.classicalLedger
      ((programIn caller noQuantum m ell width extension inverse outputs base modulus
        position).eventTrace path) =
      Reduction.classicalLedger ((scopedPower caller noQuantum m ell width extension
        base modulus position).eventTrace path.2.1) := by
  have tail := Reduction.classicalLedger_zero _
    (stageTail_classical caller noQuantum m ell width inverse outputs position path.2.2)
  rw [programIn_trace, Reduction.classicalLedger_append, Reduction.classicalLedger_append]
  change 0 + (_ + Reduction.classicalLedger
    ((stageTail caller noQuantum m ell width inverse outputs position).eventTrace path.2.2)) = _
  rw [tail, add_zero, zero_add]

end Placed

/-- The genuine inverse-scoped stage charges its own selected native power syntax. -/
lemma inverse_classicalLedger_le (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    let code := programIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      (code.eventTrace (chosen.2.2.record original outcome).2) ≤
        Power.powerClassicalBudget (oracles := .empty) (services := .empty) (width + 1)
          position.rev.val := by
  dsimp only
  intro original outcome
  let extension := inverseExtension caller noQuantum m ell width
  let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
    base modulus position environment
  let : Fintype chosen.1 := chosen.2.1
  let path := (chosen.2.2.record original outcome).2
  have paid := Power.power_actual_classicalLedger_le
    (ctx := Inner caller noQuantum m ell width)
    (Data := Physical.Registers (width + 1)) (encoding := Physical.encoding (width + 1))
    (width := width + 1) (oracles := .empty) (services := .empty)
    (Physical.qubits (width + 1)) (placed_wires caller noQuantum m ell (width + 1) extension)
    (frame (width + 1)) base modulus position.rev.val environment original outcome.2.1
  have samePath := recorded_power_path caller noQuantum m ell width inverse outputs base
    modulus position environment original outcome
  change Reduction.classicalLedger
    ((programIn caller noQuantum m ell (width + 1) extension inverse outputs base modulus
      position).eventTrace path) ≤ _
  rw [placed_classicalLedger, samePath]
  exact paid

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
