/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Program

/-! # Both actual runtime streams on the same measured bank

The first stream uses the original `ell + m` output cells. The measured
bank stays live while the classical reducer and checked inverse prepare
the actual second operand. The second stream uses the original `ell`
output cells and the same inverse phase convention.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Ctx := Stage.StageCtx caller noQuantum m ell width

private abbrev ScopedCtx := Inputs.Ctx (Ctx caller noQuantum m ell width) width

/-- The actual inverse cell stays live until the second measured stream returns. -/
def inverseRead : CInputRef (ScopedCtx caller noQuantum m ell width) (.unsignedWord width) :=
  .storage (Inputs.inverse (ctx := Ctx caller noQuantum m ell width)
    (width := width)).toCStorageRef

/-- Reduce and invert the actual original target inside the measured frame. -/
def prepareInverse (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    Circuit model (ScopedCtx caller noQuantum m ell width)
      (ScopedCtx caller noQuantum m ell width) :=
  Inputs.body (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus)

/-- Each second stage consumes the retained inverse and original modulus at full width. -/
def secondStage (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (position : Fin ell) :
    Circuit model (ScopedCtx caller noQuantum m ell width)
      (ScopedCtx caller noQuantum m ell width) :=
  Stage.programIn caller noQuantum m ell width (Inputs.extension (width := width)) true
    (secondCell caller noQuantum m ell width) (inverseRead caller noQuantum m ell width)
    (Inputs.input (Stream.input caller noQuantum m ell width modulus)) position

/-- The complete second stream stores exactly the source phase precision. -/
def secondStream (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    Circuit model (ScopedCtx caller noQuantum m ell width)
      (ScopedCtx caller noQuantum m ell width) :=
  Stream.suffixOf (secondStage caller noQuantum m ell width modulus) ell 0 (by simp)

/-- The real inverse preparation precedes the actual second stream in the same scope. -/
def second (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    Circuit model (Ctx caller noQuantum m ell width) (Ctx caller noQuantum m ell width) :=
  Inputs.scope (Ctx caller noQuantum m ell width) width
    ((prepareInverse caller noQuantum m ell width target modulus).seq
      (secondStream caller noQuantum m ell width modulus))

/-- The original first stream and paid inverse stream share the same actual physical bank. -/
def program (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    Circuit model (Ctx caller noQuantum m ell width) (Ctx caller noQuantum m ell width) :=
  (Stream.program caller noQuantum m ell width generator modulus).seq
    (second caller noQuantum m ell width target modulus)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
