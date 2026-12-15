/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Quantum.Result
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands

/-! # The actual paid table result retains the protected active-row and future-row reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset

noncomputable section

private lemma table_builder_preserves_reads {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {R : Register} {History : Type} [Fintype History]
    {width window : Nat} (source : RuntimeBuilderSource services ctx R History width window)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) {shape : CShape}
    (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (free : ∀ key ∈ source.table.outputKeys, key ∉ read.storageKeys)
    (supported : ReadSupport source.state read valid) : ReadSupport source.result read valid := by
  have original (entry : Store ctx × (services.HiddenState × History)) (basis : ctx.register.Index)
      (reference : R.Index) (invalid : ¬ valid (entry.1.read read)) :
      (source.state.block entry).matrix (basis, reference) (basis, reference) = 0 := by
    by_contra live
    exact invalid (supported entry
      ((source.state.block entry).mass_pos_of_diagonal_ne_zero _ live))
  have preserved := source.result_observed_support spec read free
    (fun value _ => valid value) original
  intro entry positive
  obtain ⟨⟨row, reference⟩, live⟩ := density_has_live_diagonal (source.result.block entry) positive
  exact Classical.byContradiction (fun invalid => live (preserved entry row reference invalid))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
