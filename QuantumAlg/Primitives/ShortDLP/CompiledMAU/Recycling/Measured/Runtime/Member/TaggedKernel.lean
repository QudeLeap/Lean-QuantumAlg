/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Chronological
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Member.Source

/-!
# Normalized source kernel at the actual chronological readout

Each measured bit is written to its genuine physical cell before the
next feedback reads that Store. The kernel retains the canonical source
motion of both control inputs and omits their common arithmetic scalar.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution
open ShortDLP.CompiledMAU.Recycling.Measured
open QuantumFourierTransform.Semiclassical (Bits)
open scoped BigOperators

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- A fixed physical readout determines the source kernel through the real feedback order. -/
def taggedSuffixKernel {bits : Nat} (selection : Fin bits → Fin (resultBits m ell))
    (N : Nat) (positive : 0 < N) (unit : (ZMod N)ˣ) :
    (remaining position : Nat) → position + remaining ≤ bits →
      Store (context caller noQuantum m ell width) → Bits remaining →
      Matrix (Fin N) (Fin N) Complex
  | 0, _, _, _, _ => 1
  | remaining + 1, position, _, store, readout =>
      let current : Fin bits := ⟨position, by omega⟩
      let outputs := fun index => resultCell caller noQuantum m ell width (selection index)
      let feedback := feedbackScalar caller noQuantum m ell width true outputs current
        position le_rfl store
      let next := taggedSuffixKernel selection N positive unit remaining (position + 1)
        (by omega) (store.write (outputs current) (.finite readout.1)) readout.2
      fun target source => ∑ bit : Fin 2, Stream.stageCoefficient 1 feedback readout.1 bit *
        next target (Stream.movedSource N positive unit current.rev.val bit source)

/-- The two tagged streams compose on the same source register in the original order. -/
def jointTaggedKernel (N : Nat) (positive : 0 < N) (generatorUnit inverseUnit : (ZMod N)ˣ)
    (store : Store (context caller noQuantum m ell width)) (readout : MemberReadouts m ell) :
    Matrix (Fin N) (Fin N) Complex :=
  let afterFirst := exponentOutputStore caller noQuantum m ell width (Fin.castAdd ell)
    (ell + m) 0 (by omega) store readout.1
  taggedSuffixKernel caller noQuantum m ell width (Fin.natAdd (ell + m)) N positive inverseUnit
    ell 0 (by simp) afterFirst readout.2 *
    taggedSuffixKernel caller noQuantum m ell width (Fin.castAdd ell) N positive generatorUnit
      (ell + m) 0 (by omega) store readout.1

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
