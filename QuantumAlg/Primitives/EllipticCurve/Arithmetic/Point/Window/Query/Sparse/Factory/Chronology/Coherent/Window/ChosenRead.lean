/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PreservedDivision

/-! # A chosen retained read and its exact division input travel together -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks divisionInputShape

private structure ChosenDivisionRead {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx) (total : Nat) where
  selection : WindowDivisionSelection bank
  retained : CInputRef (RetainedReadoutCtx ctx total) (divisionInputShape capacity)
  alignment : @selected_bank_division_ref params capacity rows high low total ctx bank
    selection = retained

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
