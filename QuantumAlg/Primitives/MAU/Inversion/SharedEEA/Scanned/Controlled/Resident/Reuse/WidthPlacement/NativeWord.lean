/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Identity

/-!
# Full-width specialization preserves the original complete native instruction word

All proofs are width-polymorphic. They retain model-owned tokens, their
parameters and ordered physical arguments for the original reused forward
and its original backward. No concrete-width gate list is evaluated.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement

noncomputable section

/-- The original forward's actual ordered native instructions are recovered at intrinsic width. -/
lemma forward_nativeWord_refl (modulus : Nat) (nontrivial : 1 < modulus) :
    (forward modulus modulus.size (Nat.le_refl _) nontrivial).nativeWord =
      (ControlledResidentReuse.forward modulus nontrivial).nativeWord :=
  ControlledResidentWidthPlacement.place_nativeWord_refl _ _

/-- The original backward's actual ordered native instructions are recovered at intrinsic width. -/
lemma backward_nativeWord_refl (modulus : Nat) (nontrivial : 1 < modulus) :
    (backward modulus modulus.size (Nat.le_refl _) nontrivial).nativeWord =
      (ControlledResidentReuse.backward modulus nontrivial).nativeWord :=
  ControlledResidentWidthPlacement.place_nativeWord_refl _ _

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement
