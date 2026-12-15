/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Persistent.Context
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Retained

/-!
# Original persistent recovery cells

Seven retained cells are allocated once in the original order: accepted,
selected word, inverse status, candidate word, reconstruction status, target
acceptance and scalar point. Every repeated attempt can reuse this same
context. The final two allocations are the canonical verification outputs.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width scalarWidth : Nat}


end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native
