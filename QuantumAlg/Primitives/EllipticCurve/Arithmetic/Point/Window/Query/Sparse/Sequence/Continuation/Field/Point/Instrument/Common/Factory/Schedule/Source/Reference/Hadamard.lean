/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Reference.Prefix

/-! # Mathematical reference support at the genuine Seed output and H input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution

namespace Query.Sparse.Source

/-- The real paid prefix and actual Seed preserve the same original reference restriction. -/
private lemma actual_bank_h_input_reference_supported
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (allowed : Reference.Index → Prop)
    (supported : ∀ record basis, ¬allowed basis.2 →
      (state.block record).matrix basis basis = 0) :
    let source := actualBankSeedHSource data services environment Reference state
    ∀ record basis, ¬allowed basis.2 →
      (((Seed.code (services := services) source.physical).execute source.environment Reference
        source.state).block record).matrix basis basis = 0 := by
  intro source
  have input := actual_bank_seed_input_reference_supported data services environment Reference
    state allowed supported
  exact ((actual_unitary_reference_supported (allowAllocation := false)
    (operations := BitWord.model) (services := services)
    (Seed.native source.physical) source.environment) Reference allowed source.state input)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
