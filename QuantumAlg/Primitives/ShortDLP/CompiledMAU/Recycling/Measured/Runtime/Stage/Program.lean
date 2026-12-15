/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail

/-! # Actual paid-power semiclassical stage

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

/-- The unchanged measured caller and original physical bank. -/
abbrev StageCtx := Measured.context caller noQuantum m ell width

def frame : (width : Nat) → MAC.Frame (Physical.encoding width) width
  | 0 => ()
  | width + 1 => Physical.layout (width + 1)

def powerCode (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    {bits : Nat} (position : Fin bits) :
    Circuit model (StageCtx caller noQuantum m ell width) (StageCtx caller noQuantum m ell width) :=
  Power.program (oracles := .empty) (services := .empty) (Physical.qubits width)
    (context_wires caller noQuantum m ell width) position.rev.val (frame width) base modulus

def headCode : Circuit model (StageCtx caller noQuantum m ell width)
    (StageCtx caller noQuantum m ell width) false :=
  .unitary (single caller noQuantum m ell width Gate.HOp)

def program (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) :
    Circuit model (StageCtx caller noQuantum m ell width) (StageCtx caller noQuantum m ell width) :=
  (Circuit.embed (ContextEmbedding.identity _) (headCode caller noQuantum m ell width)).seq
    ((powerCode caller noQuantum m ell width base modulus position).seq
      (.embed (ContextEmbedding.identity _)
        (stageTail caller noQuantum m ell width inverse outputs position)))


end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
