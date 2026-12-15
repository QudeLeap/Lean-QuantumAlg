/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution

/-! # Actual stored-base semiclassical stream record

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

/-- One chronology composes the complete actual records for every typed stage. -/
def suffixActualOf {ctx : RuntimeCtx .quantum} {bits : Nat}
    (stage : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (actualStage : ∀ position, RecordedInstrument.Packed (stage position) environment) :
    (remaining position : Nat) → (bounded : position + remaining ≤ bits) →
      RecordedInstrument.Packed
        (suffixOf stage remaining position bounded) environment
  | 0, _, _ => (Capacity.identityInstrument environment).recorded.pack
  | remaining + 1, position, bounded =>
      let head := actualStage ⟨position, by omega⟩
      let tail := suffixActualOf stage environment actualStage remaining (position + 1) (by omega)
      letI : Fintype head.1 := head.2.1
      letI : Fintype tail.1 := tail.2.1
      (head.2.2.seq tail.2.2).pack

/-- Real Stages keep the actual returned Store, service state and all output histories. -/
def suffixActualOn {bits : Nat}
    (outputs : Fin bits → CWriteRef (Ctx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (environment : model.Environment) :
    (remaining position : Nat) → (bounded : position + remaining ≤ bits) →
      RecordedInstrument.Packed
        (suffixOn caller noQuantum m ell width outputs base modulus remaining position bounded)
        environment :=
  suffixActualOf (Stage.program caller noQuantum m ell width true outputs base modulus) environment
    (fun position => Stage.actual caller noQuantum m ell width true outputs base modulus
      position environment)

/-- The first-stream specialization retains the original finite witnesses and paths. -/
def suffixActual (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    (remaining position : Nat) → (bounded : position + remaining ≤ ell + m) →
      RecordedInstrument.Packed
        (suffix caller noQuantum m ell width base modulus remaining position bounded) environment :=
  suffixActualOn caller noQuantum m ell width (firstCell caller noQuantum m ell width)
    (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
    environment

/-- The actual complete stream supplies its own finite witnesses and typed Paths. -/
def actual (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    RecordedInstrument.Packed (program caller noQuantum m ell width base modulus) environment :=
  suffixActual caller noQuantum m ell width base modulus environment (ell + m) 0 (by omega)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
