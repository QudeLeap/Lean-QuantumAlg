/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.First
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Pair.Paths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.ThreeBit

/-! # Same-code actual first-rotation readback for three-bit orders 6 and 7 -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private lemma fixtureInputLayout (side : Fin 2) : (threeBitBank side).InputLayout := by
  fin_cases side
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      fixtureSuffixDistinct _, ?_, ?_, ?_, ?_⟩
  all_goals
    intro index
    fin_cases index <;> decide

private lemma fixturePrefixLayout (side : Fin 2) : (threeBitBank side).PrefixLayout := by
  fin_cases side
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩
      · constructor <;> decide
      · constructor <;> decide
      · constructor <;> decide
      · constructor <;> decide
      · intro index
        fin_cases index <;> constructor <;> decide
    · intro index
      fin_cases index <;> constructor <;> decide
    · intro index
      fin_cases index <;> constructor <;> decide
    · intro index
      fin_cases index <;> constructor <;> decide
    · intro index
      fin_cases index <;> constructor <;> decide
    · intro index observed
      fin_cases index <;> fin_cases observed <;> constructor <;> decide
    · intro index
      fin_cases index <;> constructor <;> decide
    · intro index earlier different
      fin_cases index <;> fin_cases earlier <;>
        first | exact False.elim (different rfl) | constructor <;> decide
    · intro index
      fin_cases index <;> constructor <;> decide

private lemma threeBitBank_first_six (oracles : OracleModel) (side : Fin 2)
    (store : Store (fixtureContext side)) (word : (store.read (readWord
      (threeBitBank side).order)).toNat = 6) :
    ∃ parameters : AlgorithmGate.Ratio.Words 1 4,
      bankGapBranch (oracles := oracles) (threeBitBank side) ⟨3, by decide⟩ store =
        Sum.inl (Sum.inl parameters, ()) ∧ parameters.2.val = 3 := by
  obtain ⟨parameters, path, _, divisor⟩ := (threeBitBank side).firstRotation_readback
    (oracles := oracles) (fixtureInputLayout side) (fixturePrefixLayout side) store
    (N := 6) (by decide) (by decide) word ⟨3, by decide⟩ ⟨0, by decide⟩ rfl (by decide)
  exact ⟨parameters, path, divisor⟩

private lemma threeBitBank_first_seven (oracles : OracleModel) (side : Fin 2)
    (store : Store (fixtureContext side)) (word : (store.read (readWord
      (threeBitBank side).order)).toNat = 7) :
    ∃ parameters : AlgorithmGate.Ratio.Words 1 4,
      bankGapBranch (oracles := oracles) (threeBitBank side) ⟨0, by decide⟩ store =
        Sum.inl (Sum.inl parameters, ()) ∧ parameters.2.val = 7 := by
  obtain ⟨parameters, path, _, divisor⟩ := (threeBitBank side).firstRotation_readback
    (oracles := oracles) (fixtureInputLayout side) (fixturePrefixLayout side) store
    (N := 7) (by decide) (by decide) word ⟨0, by decide⟩ ⟨0, by decide⟩ rfl (by decide)
  exact ⟨parameters, path, divisor⟩

private def recordedPairPaths (oracles : OracleModel) (store : Store fixtureCaller) :
    ((threeBitBank 0).circuit (oracles := oracles)).Path ×
      ((threeBitBank 1).circuit (oracles := oracles)).Path :=
  (twoBankPreparationRecord (oracles := oracles) fixturePlacement fixtureBorrowed
    (threeBitBank 0).record (threeBitBank 1).record store).2.2

/-- Both recorded first rotations of the same physical caller read 3 or 7 from the live Store. -/
lemma threeBitPair_firstRotations (oracles : OracleModel) :
    let six := recordedPairPaths oracles (fixtureStore 6)
    let seven := recordedPairPaths oracles (fixtureStore 7)
    let atFirst (side : Fin 2) (index : Fin (slotPairs 3).length)
        (path : ((threeBitBank side).circuit (oracles := oracles)).Path) (value : Nat) :=
      ∃ parameters : AlgorithmGate.Ratio.Words 1 4,
        (threeBitBank side).gapBranchInRecord (oracles := oracles) index path =
          Sum.inl (Sum.inl parameters, ()) ∧ parameters.2.val = value
    atFirst 0 ⟨3, by decide⟩ six.1 3 ∧
      atFirst 1 ⟨3, by decide⟩ six.2 3 ∧
      atFirst 0 ⟨0, by decide⟩ seven.1 7 ∧
      atFirst 1 ⟨0, by decide⟩ seven.2 7 := by
  let sixBanks := copiedStores (oracles := oracles) fixturePlacement fixtureBorrowed
    (fixtureStore 6)
  let sevenBanks := copiedStores (oracles := oracles) fixturePlacement fixtureBorrowed
    (fixtureStore 7)
  have six := bankCopies_both_reads (oracles := oracles) fixturePlacement fixtureBorrowed
    (fixtureStore 6) (by decide) (by decide)
  have seven := bankCopies_both_reads (oracles := oracles) fixturePlacement fixtureBorrowed
    (fixtureStore 7) (by decide) (by decide)
  rw [fixtureOrder 6] at six
  rw [fixtureOrder 7] at seven
  have sixPaths : recordedPairPaths oracles (fixtureStore 6) =
      (((threeBitBank 0).record (oracles := oracles) sixBanks.1).2,
        ((threeBitBank 1).record (oracles := oracles) sixBanks.2).2) :=
    twoBankPreparation_parallel_paths (oracles := oracles) fixturePlacement fixtureBorrowed
      (fixtureStore 6)
  have sevenPaths : recordedPairPaths oracles (fixtureStore 7) =
      (((threeBitBank 0).record (oracles := oracles) sevenBanks.1).2,
        ((threeBitBank 1).record (oracles := oracles) sevenBanks.2).2) :=
    twoBankPreparation_parallel_paths (oracles := oracles) fixturePlacement fixtureBorrowed
      (fixtureStore 7)
  dsimp only
  rw [sixPaths, sevenPaths]
  exact ⟨threeBitBank_first_six oracles 0 _ six.1, threeBitBank_first_six oracles 1 _ six.2,
    threeBitBank_first_seven oracles 0 _ seven.1, threeBitBank_first_seven oracles 1 _ seven.2⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
