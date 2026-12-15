/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Scan
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Scan.Selection
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Scan.Result

/-!
# The cell type of the original completed Shor scan

The original finite loop uses the scan imported by its completion. Its
record and paid pack are exposed under a distinct namespace so that
consumers can also import the newer standalone storage interface.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.LegacyScan

open Execution

noncomputable section

/-- The same native cell record that the original completion consumes. -/
abbrev Cells := @NativeFactorScan.Cells

/-- The original scan separation hypothesis on its actual references. -/
abbrev Separated := @NativeFactorScan.Separated

/-- The original stored candidate bit and word used by the selector. -/
abbrev selectorInputs := @NativeFactorScan.selectorInputs

/-- The original selector uses the same retained destination references. -/
abbrev selectorRefs := @NativeFactorScan.selectorRefs

/-- The original stored two-cell latch observation. -/
abbrev latchValue := @NativeFactorScan.latchValue

/-- The original finite tail's paid packing operation. -/
abbrev packOp := @NativeFactorScan.packOp

/-- The same paid pack writes the actual persistent latch. -/
lemma pack_result {kind : ProblemKind} {ctx : RuntimeCtx kind} {N : Nat} (cells : Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) (store : Store ctx) :
    (store.applyOp (packOp cells result)).read (.storage result.toCStorageRef) =
      latchValue cells store :=
  NativeFactorScan.pack_result cells result store

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.LegacyScan
