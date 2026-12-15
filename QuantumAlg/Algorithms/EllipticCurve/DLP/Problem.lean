/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Init
import all QuantumAlg.Util.EllipticCurve
public import QuantumAlg.Util.EllipticCurve
public import QuantumAlg.Util.FiniteCyclicDLP
public import QuantumAlg.Util.EllipticCurve.DLP
import all QuantumAlg.Util.EllipticCurve.DLP

/-! # The canonical hidden scalar of an elliptic-curve discrete logarithm instance -/

section

namespace QuantumAlg
namespace EllipticCurve
namespace PrimeFieldShortWeierstrass
namespace ECDLP
namespace Canonical

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- A canonical hidden scalar selected from the subgroup-membership promise. -/
def secret (I : ECDLPInstance E) : ZMod I.subgroupOrder :=
  Classical.choose I.target_mem_span

/-- The selected scalar satisfies the actual elliptic-curve group equation. -/
lemma secret_spec (I : ECDLPInstance E) :
    ECDLPInstance.CandidateScalar I (secret I) :=
  Classical.choose_spec I.target_mem_span

end

end Canonical
end ECDLP
end PrimeFieldShortWeierstrass
end EllipticCurve
end QuantumAlg

end
