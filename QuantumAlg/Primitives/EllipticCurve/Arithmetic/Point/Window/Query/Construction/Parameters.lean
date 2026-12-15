/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Pattern
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Frame.Columns
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Query.Placement

/-! # Select the original physical table reference for each sparse query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QueryConstruction

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {fieldWidth lowWidth highRemaining : Nat}
  (placement : ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
    encoding ctx fieldWidth lowWidth highRemaining)
  (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx
    fieldWidth (2 ^ (highRemaining + lowWidth + 1)))

/-- The occurrence chooses the original stored column before both load and unlookup. -/
def parameters (occurrence : Fin 6) :
    RuntimeTable.CycleParameters encoding ctx fieldWidth lowWidth highRemaining :=
  placement.parameters (.storage (arrays.column (QueryColumns.column occurrence)).toCStorageRef)

/-- Every Store is read through exactly the originally selected table reference. -/
lemma parameters_source_read (occurrence : Fin 6) (store : Store ctx) :
    store.read (parameters placement arrays occurrence).source =
      store.read (.storage (arrays.column (QueryColumns.column occurrence)).toCStorageRef) := rfl

end

end QueryConstruction

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
