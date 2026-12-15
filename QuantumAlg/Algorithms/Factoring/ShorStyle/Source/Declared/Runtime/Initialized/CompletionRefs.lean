/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized

/-! # Original caller references at the completed-round boundary -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Initialized

noncomputable section

/-- The original initialized bank on which the complete round runs. -/
abbrev completionBank := @bank

/-- The four original retained references in the cell record consumed by the complete round. -/
abbrev completionCells := @cells

/-- The actual original initialization run that supplies those references. -/
abbrev completionReady := @ready

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Initialized
