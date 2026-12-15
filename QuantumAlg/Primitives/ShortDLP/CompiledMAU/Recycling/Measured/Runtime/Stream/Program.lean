/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation

/-! # Actual stored-base semiclassical stream program

Only public chronology selects code. Actual modulus/base reads retain N=1, even and full-capacity
moduli. The original physical bank, all returned records and arbitrary references remain present.
Width zero retains each whole Stage's real H/feedback/H/MZ/reset; it is not a whole-stream identity.
The source follows the unchanged semiclassical order [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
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
open scoped BigOperators
attribute [local instance] Classical.decEq

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- The unchanged original measured caller and physical bank. -/
private abbrev Ctx := Stage.StageCtx caller noQuantum m ell width

/-- Lift an original caller reference through the existing physical input frame. -/
def input {shape : CShape} (ref : CInputRef caller shape) :
    CInputRef (Ctx caller noQuantum m ell width) shape :=
  PreparationObservation.preparedInput caller noQuantum m ell width ref

/-- The fixed chronological suffix stores each selected position of its actual stage family. -/
def suffixOf {ctx : RuntimeCtx .quantum} {bits : Nat}
    (stage : Fin bits → Circuit model ctx ctx) :
    (remaining position : Nat) → position + remaining ≤ bits → Circuit model ctx ctx
  | 0, _, _ => .id _
  | remaining + 1, position, bounded =>
      (stage ⟨position, by omega⟩).seq
        (suffixOf stage remaining (position + 1) (by omega))

/-- The actual output references determine the original reversed powers and feedback indices. -/
def suffixOn {bits : Nat}
    (outputs : Fin bits → CWriteRef (Ctx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord (width + 1))) :
    (remaining position : Nat) → position + remaining ≤ bits →
      Circuit model (Ctx caller noQuantum m ell width) (Ctx caller noQuantum m ell width) :=
  suffixOf (Stage.program caller noQuantum m ell width true outputs base modulus)

/-- The original first-stream specialization keeps its complete syntax and path types. -/
def suffix (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    (remaining position : Nat) → position + remaining ≤ ell + m →
      Circuit model (Ctx caller noQuantum m ell width) (Ctx caller noQuantum m ell width) :=
  suffixOn caller noQuantum m ell width (firstCell caller noQuantum m ell width)
    (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)

/-- The complete first stream uses only the original public bit count. -/
def program (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    Circuit model (Ctx caller noQuantum m ell width) (Ctx caller noQuantum m ell width) :=
  suffix caller noQuantum m ell width base modulus (ell + m) 0 (by omega)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
