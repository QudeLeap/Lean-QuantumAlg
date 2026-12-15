/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.WorkspacePrefix
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail

/-! # The actual stage beside a live classical workspace prefix

The prefix preserves the measured bank and supplies the real powered operand
to the same native power program. The original head and tail execute by
placing their complete strict paths, including the original output cells.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage

open Execution Execution.Instrument ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Exponentiation.Gidney.Measured.Runtime

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat) {inner : RuntimeCtx .quantum}
  (extension : WorkspacePrefix (StageCtx caller noQuantum m ell width) inner)

include extension in
private lemma placed_wires :
    (Physical.qubits width).toQuantum.wires = inner.quantumLayout.wires :=
  (context_wires caller noQuantum m ell width).trans
    (Instrument.WorkspacePrefix.wires extension)

/-- The same H, paid power, feedback and measured reset with actual prefix operands. -/
def programIn (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef inner (.unsignedWord width))
    (modulus : CInputRef inner (.unsignedWord (width + 1)))
    (position : Fin bits) : Circuit model inner inner :=
  (Circuit.embed extension.contextEmbedding (headCode caller noQuantum m ell width)).seq
    ((Power.program (oracles := .empty) (services := .empty) (Physical.qubits width)
      (placed_wires caller noQuantum m ell width extension) position.rev.val (frame width)
      base modulus).seq
      (.embed extension.contextEmbedding
        (stageTail caller noQuantum m ell width inverse outputs position)))

/-- The actual placed stage preserves the whole input record and arbitrary Reference. -/
def actualIn (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef inner (.unsignedWord width))
    (modulus : CInputRef inner (.unsignedWord (width + 1))) (position : Fin bits)
    (environment : model.Environment) :
    RecordedInstrument.Packed
      (programIn caller noQuantum m ell width extension inverse outputs base modulus position)
      environment :=
  let powered := Power.actual (oracles := .empty) (services := .empty) (Physical.qubits width)
    (placed_wires caller noQuantum m ell width extension) position.rev.val environment
    (frame width) base modulus
  letI : Fintype powered.1 := powered.2.1
  let head := Instrument.embedWorkspacePrefix extension
    (headInstrument caller noQuantum m ell width environment)
  let tail := Instrument.embedWorkspacePrefix extension
    (tailInstrument caller noQuantum m ell width inverse outputs position environment)
  (head.recorded.seq (powered.2.2.seq tail.recorded)).pack

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
