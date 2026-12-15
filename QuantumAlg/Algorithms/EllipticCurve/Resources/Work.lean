/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.Resources.Guarantees
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Bounds
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Guarantees
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Bounds
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Elementary
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Measured
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Windows
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Budget.Values
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Storage
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Fold
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Util.Nat.SuccessParameters

/-! # Classical operation ceilings for all paths and each supported order branch -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open FixedPrime.Classical FixedPrime.Classical.Elementary

/-- The two streams charge a separate tail at its own width. -/
public def windowOperations (w s : Nat) : Nat := scheduleWork w s

/-- An elementary allowance for the scan, including the order test and the final transfers. -/
public def scanOperations (w s : Nat) : Nat := scanCost w s + 2

/-- The measured attempts include the first draw in setup and one draw per retry. -/
public def largeOperations (w s later price : Nat) : Nat :=
  comparison s + setupCost w s + measuredWork w s price (checkerCost w s) later

/-- On arbitrary paths, charge both preparation arms and the more expensive continuation. -/
public def allOperations (w s later price : Nat) : Nat :=
  scanCost w s + setupCost w s + max 2 (measuredWork w s price (checkerCost w s) later)

open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open EncodedBit.WindowLookup EncodedBit.WindowLookup.RuntimeTable

private lemma feedback_eq (extra high low : Nat) :
    FixedInsertion.Word.selectedCeiling (extra + 3) low high =
      if WordPhase.affordable extra low high then
        (FixedInsertion.Word.wordLimits extra low high).2
      else (FixedInsertion.Word.bitLimits (extra + 3) low high).2 := by
  simp only [FixedInsertion.Word.selectedCeiling, FixedInsertion.Word.selectedLimits,
    apply_ite Prod.snd]

open Query.Sparse.Sequence.BankScopeProgramData

/-- Arithmetic evaluation of the actual selector, table bank and two stream tails. -/
public lemma windowOperations_eq (w s : Nat) (wide : 3 ≤ w) :
    let z := (w - 1).log2 - 1
    let overhead := 6 * w + 8 * z + 8
    let saving := 4 + w * 4 - (10 + 4 * z)
    let seed : Nat := Nat.pow 2 (z + 1) - 2 + 2 * z
    let price : Nat → Nat := fun active =>
      let low := min (active / 2) w.log2
      let high := active - 1 - low
      let k := high + low
      let fast := decide (overhead ≤ 2 * saving) ||
        decide (overhead ≤ 2 * (Nat.pow 2 high * (Nat.pow 2 low * saving)))
      let query : Nat := if fast then
          2 * Nat.pow 2 k * (w + (5 + 2 * z)) + (1 + 2 * w + seed)
        else 2 * Nat.pow 2 k * w + (1 + Nat.pow 2 (high + 1) * Nat.pow 2 low * (2 * w + 1))
      let build := 154 + 30 * w + k * (60 * w + 139) + 270 * (Nat.pow 2 k - 1)
      Nat.add build (Nat.add (Nat.mul 6 query) (2 * (2 * w + 5)))
    let tail := (s + 4) % 16
    windowOperations w s = (2 * ((s + 4) / 16)) • price 16 +
      if tail = 0 then 0 else 2 • price tail := by
  obtain ⟨extra, rfl⟩ : ∃ extra, w = extra + 3 := ⟨w - 3, by omega⟩
  simp only [windowOperations, scheduleWork, Sampling.queryTotal, Sampling.queryCost, bankWork,
    ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.constructionBudget_next, feedbackWork,
    feedback_eq, WordPhase.affordable, WordPhase.setupSize, WordPhase.addressSaving,
    FixedInsertion.Word.wordLimits, FixedInsertion.Word.bitLimits, RuntimeParity.Word.passes,
    RuntimeParity.Word.rounds, RuntimeParity.Word.Workspace.seedCost]
  all_goals rfl

/-- Joint evaluation uses the same preparation, verification and retry prices in each branch. -/
public lemma operation_bounds_eq (w s later price : Nat) :
    let bits := s + 4
    let test := (s + 1) * 2 + 2
    let steps := min (1 + 4096 * bits) (Nat.pow 2 s)
    let scan := test + (1 + (s * 2 + (1 + 2) + (steps * (30 * w + 157) + 2)))
    let product := 2 * (30 * w + 148)
    let draw := 2 * s + 11 + s * product
    let prepare := draw + (15 + 2 * ((s + 3) / 16 * (16 * (30 * w + 127))))
    let check := 36 * bits + 107 + (1 + (2 + bits * product) + (8 + (1 + 1)))
    let opening := w + w + (0 + price) + check
    let retry := draw + (0 + (w + w)) + (price + check)
    let measured := opening + later * retry + 1
    scanOperations w s = scan + 2 ∧
    largeOperations w s later price = test + prepare + measured ∧
    allOperations w s later price = scan + prepare + max 2 measured :=
  ⟨rfl, rfl, rfl⟩

public lemma operations_le (p w s later : Nat) (prime : p.Prime) (large : 3 < p)
    (fits : p < 2 ^ w) {price : Nat} (windows : windowOperations w s = price) :
    (ceilings p w s (later + 1) prime large fits).operations ≤ allOperations w s later price :=
  FixedPrime.Classical.Elementary.operations_le w s later windows

public lemma supported_small_le (w s order later : Nat) (small : order ≤ 1 + 4096 * (s + 4)) :
    supportedLimit w s order (later + 1) ≤ scanOperations w s :=
  FixedPrime.Classical.Elementary.supported_small_le w s later small

public lemma supported_large_le (w s order later : Nat) {price : Nat}
    (windows : windowOperations w s = price) (big : 1 + 4096 * (s + 4) < order) :
    supportedLimit w s order (later + 1) ≤ largeOperations w s later price :=
  FixedPrime.Classical.Elementary.supported_large_le w s later windows big

end

end QuantumAlg.EllipticCurve.LogicalResources
