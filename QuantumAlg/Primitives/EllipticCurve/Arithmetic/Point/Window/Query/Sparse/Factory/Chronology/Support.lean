/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Live
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Row

/-! # Supported later sparse columns use the measured row and the paid table values -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalAlgorithms.EllipticCurve Window.Source

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
  {History : Type} [Fintype History]
  (source : SeedHExecutionSource params capacity ctx services Reference History)
  (witness : Input.Witness capacity scalarWidth)
  (offset : CInputRef ctx (PointEquality.RawPointShape capacity))
  (position : ChronologicalPosition scalarWidth)

private abbrev ChronologicalRecord (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel)
    (History : Type) := Store ctx × (services.HiddenState × (History × (Unit × Unit)))

private def PrefixColumnAt (record : ChronologicalRecord ctx services History)
    (row : (ctx.register.prod Reference).Index) (branch : originalCompleteBranch scalarWidth) :
    Prop :=
  let value := record.1.read offset
  originalFirstGoodEvent witness value branch = true ∧
    ChronologicalDigitMatches source.physical branch position row.1 ∧
    ChronologicalBasisMatches source.physical witness value branch position row.1

private def chronologicalSelected (record : ChronologicalRecord ctx services History)
    (row : (ctx.register.prod Reference).Index) : Prop :=
  ∃ branch, PrefixColumnAt source witness offset position record row branch

private def zeroCompleteBranch (scalarWidth : Nat) : originalCompleteBranch scalarWidth :=
  (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)

private def chronologicalLabels (record : ChronologicalRecord ctx services History)
    (row : (ctx.register.prod Reference).Index) := by
  classical
  let branch := if selected : chronologicalSelected source witness offset position record row then
    Classical.choose selected else zeroCompleteBranch scalarWidth
  exact chronologicalRowMathData source.physical witness (record.1.read offset)
    branch position row.1

private def ChronologicalSeedReads {length : Nat} (table : TableFrame ctx capacity length) : Prop :=
  let index := chronologicalStep (scalarWidth := scalarWidth) position
  ∀ (record : Store ctx × (services.HiddenState × History)),
    0 < (source.state.block record).mass →
    rawOffsetDomain witness (record.1.read offset) ∧
    TableFrame.TableValue witness.curve table
      (signedRowPoint witness (index.stream.val != 0) (originalWindowTableIndex index))
      record.1

private def ChronologicalSelectedDomain {length : Nat} (table : TableFrame ctx capacity length)
    (record : ChronologicalRecord ctx services History)
    (row : (ctx.register.prod Reference).Index) : Prop :=
  numericalInputDomain source.physical table
    (chronologicalLabels source witness offset position record row) record.1 row.1

private lemma chronological_selected_domain {length : Nat}
    (table : TableFrame ctx capacity length)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (sameStream : source.physical.stream =
      (chronologicalStep (scalarWidth := scalarWidth) position).stream)
    (sameWidth : source.physical.width =
      (chronologicalStep (scalarWidth := scalarWidth) position).queryHighRemaining capacity +
        (chronologicalStep (scalarWidth := scalarWidth) position).queryLowWidth capacity)
    (post : ChronologicalSeedReads source witness offset position table)
    (record : ChronologicalRecord ctx services History)
    (row : (ctx.register.prod Reference).Index)
    (selected : chronologicalSelected source witness offset position record row)
    (live : (source.fullActualBlocks record).matrix row row ≠ 0) :
    ChronologicalSelectedDomain source witness offset position table record row := by
  let prior : Store ctx × (services.HiddenState × History) :=
    (record.1, (record.2.1, record.2.2.1))
  obtain ⟨input, inputLive, _⟩ := actual_seed_h_input source record row live
  have mass := (source.state.block prior).mass_pos_of_diagonal_ne_zero input inputLive
  obtain ⟨domain, values⟩ := post prior mass
  have chosen := Classical.choose_spec selected
  rcases chosen with ⟨good, digit, basis⟩
  dsimp only [ChronologicalSelectedDomain, chronologicalLabels]
  rw [dite_eq_left selected]
  exact chronological_domain_from_matched_row source.physical table witness large
    (record.1.read offset) domain _ good position sameStream sameWidth
    record.1 values row.1 digit basis

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
