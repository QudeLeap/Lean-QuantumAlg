/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.ResourceBounds
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters

/-! # RSA-2048 preserves the five original physical native coordinate multiplicities -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime
open MAU.Multiplication.Gidney.Measured.Runtime

noncomputable section

private abbrev Model := RSA.Measured.Runtime.Model

open RSA.Measured.Runtime

private def toffoliEvent : Resource.Event Model := .gate .toffoli
private def cnotEvent : Resource.Event Model := .gate .cnot
private def singleQubitEvent : Resource.Event Model := .gate .singleQubit
private def measurementEvent : Resource.Event Model := .measurement (2 : ℕ+)
private def preparationEvent : Resource.Event Model := .preparation (2 : ℕ+)

private def namedCoordinates (toffolis cnots singleQubits measurements preparations : Nat) :
    List (Resource.Event Model × Nat) :=
  [(toffoliEvent, toffolis), (cnotEvent, cnots), (singleQubitEvent, singleQubits),
    (measurementEvent, measurements), (preparationEvent, preparations)]

private def singleQubitCount (rows width measured first ell bank rounds : Nat) : Nat :=
  let rowTotal := Nat.mul rows (Nat.sub (Nat.mul 12 width) 16)
  let feedback := Nat.add (Nat.choose first 2) (Nat.choose ell 2)
  let stages := Nat.add (Nat.mul 3 measured) feedback
  Nat.succ (Nat.mul rounds (Nat.succ (Nat.add rowTotal (Nat.add stages bank))))

private def quantumCoordinates (width m ell members count : Nat) :
    List (Resource.Event Model × Nat) :=
  let first : Nat := ell + m
  let measured : Nat := first + ell
  let rows : Nat := measured * (2 * width)
  let rounds : Nat := members * count
  let bank : Nat := 2 * width + 4
  let toffolis : Nat := rounds * (rows * (14 * width - 23) + measured * width)
  let cnots : Nat := rounds * (rows * (54 * width - 90) + measured * (2 * width))
  let singleQubits : Nat := singleQubitCount rows width measured first ell bank rounds
  let rowMeasurements : Nat := Nat.mul rows (Nat.mul 2 (Nat.sub width 2))
  let measurements : Nat := Nat.mul rounds (Nat.add rowMeasurements (Nat.add measured bank))
  namedCoordinates toffolis cnots singleQubits measurements bank

/-- The complete native allowance uses literal coordinate multiplicities. -/
def literalPositiveQuantumBudget (width m ell members count : Nat) : ResourcePool Model :=
  ResourcePool.ofCounts (quantumCoordinates width m ell members count)

private lemma quantumPart_add (first second : ResourcePool Model) :
    Member.Trial.quantumPart (first + second) =
      Member.Trial.quantumPart first + Member.Trial.quantumPart second :=
  Multiset.filter_add _ _ _

private lemma quantumPart_scale (count : Nat) (pool : ResourcePool Model) :
    Member.Trial.quantumPart (count • pool) = count • Member.Trial.quantumPart pool := by
  induction count with
  | zero => rfl
  | succ count earlier => rw [succ_nsmul, quantumPart_add, earlier, succ_nsmul]

private lemma reset_quantumPart (width : Nat) :
    Member.Trial.quantumPart (BankReset.eventBudget width) = BankReset.eventBudget width := by
  simp only [BankReset.eventBudget, quantumPart_add, quantumPart_scale]
  rfl

private lemma seed_quantumPart (width : Nat) :
    Member.Trial.quantumPart (Preparation.seedEventBudget width) =
      ResourcePool.singleton (model := Model) (.gate .singleQubit) := by
  rw [Preparation.seedEventBudget, quantumPart_add]
  rfl

section Generic

variable [RSA.Configuration]

/-- The public ledger may use literal coordinates without changing any multiplicity. -/
lemma positiveQuantumBudget_eq_literal (N count : Nat) :
    positiveQuantumBudget N count =
      literalPositiveQuantumBudget (arithmeticBits N) (shortLogBits N) (tradeoffBits N)
        RSA.membersPerBatch count := by
  classical
  unfold positiveQuantumBudget membersOddQuantumPool Member.Trial.roundOddQuantumPool
  rw [reset_quantumPart, seed_quantumPart]
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [preparationQuantumBudget, literalPositiveQuantumBudget, quantumCoordinates,
    namedCoordinates, toffoliEvent, cnotEvent, singleQubitEvent, measurementEvent, preparationEvent,
    Member.programOddQuantumPool, Stream.suffixOddPool, Stream.oddBasePool, Clean.oddPool,
    MAC.oddRowPool, Stage.tailPool, ShortDLP.CompiledMAU.Recycling.Measured.Resources.oneQubit,
    ShortDLP.CompiledMAU.Recycling.Measured.Resources.oneMeasurement,
    MAU.Addition.Gidney.Measured.Instruction.coordinatePool,
    ShortDLP.CompiledMAU.Recycling.Measured.Resources.feedbackWork,
    Nat.mul_zero, Nat.add_zero, zero_nsmul, zero_add, BankReset.eventBudget, ResourcePool.scale,
    ResourcePool.ofCounts_cons, ResourcePool.ofCounts_nil, ResourcePool.count_add,
    ResourcePool.count_nsmul, ResourcePool.count_singleton, ResourcePool.count_zero]
  cases event with
  | classicalQuery impossible => exact nomatch impossible
  | oracle impossible => exact nomatch impossible
  | classicalOperation coordinate => simp
  | gate coordinate =>
      cases coordinate with
      | toffoli => simp; ring
      | cnot => simp; ring
      | singleQubit => simp [singleQubitCount, Nat.succ_eq_add_one]; ring
  | preparation dimension => by_cases same : (2 : ℕ+) = dimension <;> simp [same]
  | measurement dimension =>
      by_cases same : (2 : ℕ+) = dimension
      · simp [same]
        ring
      · simp [same]


end Generic

attribute [local instance] RSA.Configuration.rsa2048

private def fixedCoordinates : List (Resource.Event Model × Nat) :=
  namedCoordinates 19_254_517_596_160 74_265_936_855_040 16_506_186_343_601
    2_750_117_806_640 4_100

/-- Four chronological batches retain the exact old gate and physical measurement ceilings. -/
def quantumLedger : ResourcePool Model := ResourcePool.ofCounts fixedCoordinates

private lemma fixedCoordinateAmounts :
    quantumCoordinates 2048 1025 513 20 4 = fixedCoordinates := by
  norm_num [quantumCoordinates, fixedCoordinates, singleQubitCount, Nat.choose_two_right]

/-- Width specialization does not change any multiplicity of the actual odd-input allowance. -/
lemma positiveQuantumBudget_eq_ledger {N : Nat} (widths : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.positiveQuantumBudget N 4 = quantumLedger := by
  calc
    _ = literalPositiveQuantumBudget (arithmeticBits N) (shortLogBits N) (tradeoffBits N)
        RSA.membersPerBatch 4 := positiveQuantumBudget_eq_literal N 4
    _ = literalPositiveQuantumBudget 2048 1025 513 20 4 := by
      have members : RSA.membersPerBatch = 20 := rfl
      have width : arithmeticBits N = 2048 :=
        (NativeRSA2048.model_arithmeticBits_eq widths).trans rfl
      rw [NativeRSA2048.model_shortLogBits_eq widths, NativeRSA2048.model_tradeoffBits_eq widths,
        width, members]
    _ = _ := congrArg (ResourcePool.ofCounts (model := Model)) fixedCoordinateAmounts

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
