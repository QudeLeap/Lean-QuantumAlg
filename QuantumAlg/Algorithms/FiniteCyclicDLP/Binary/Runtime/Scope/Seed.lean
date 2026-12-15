/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Initial
import all QuantumAlg.Core.Execution.Preparation.Seed
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation

/-! # The real borrowed-input prefix initializes the full native bank to zero -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma preparedBank_zero :
    preparedEmptyBasisEquiv (inputContext geometry G) ⟨3⟩ geometry.layout
      (bankFresh geometry G) (bankDisjoint geometry G) rfl geometry.layout.zeroLabel =
      (bankContext geometry G).quantumLayout.zeroLabel := by
  have wires := bankWires geometry G
  rw [preparedEmptyBasisEquiv_eq_basisOfEqualWires (inputContext geometry G) ⟨3⟩ geometry.layout
    (bankFresh geometry G) (bankDisjoint geometry G) rfl wires]
  funext target
  obtain ⟨index, rfl⟩ := (positionsOfEqualWires geometry.layout
    (bankContext geometry G).quantumLayout wires).surjective target
  apply Fin.ext
  exact basisOfEqualWires_value geometry.layout (bankContext geometry G).quantumLayout wires
    geometry.layout.zeroLabel index

/-- The actual supplied-input prefix has its pure local zero seed in every reference extension. -/
lemma prepareBank_seeded (environment : (geometry.model G).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (inputContext geometry G) Reference ((geometry.model G).HiddenState × History)) :
    BasisSeeded.Holds (bankContext geometry G).quantumLayout.zeroLabel
      ((prepareBank geometry G).execute environment Reference state) := by
  have source := Circuit.prepareZero_empty_seeded (ctx := inputContext geometry G)
    ⟨3⟩ geometry.layout (bankFresh geometry G) (bankDisjoint geometry G) rfl environment state
  change BasisSeeded.Holds
    (preparedEmptyBasisEquiv (inputContext geometry G) ⟨3⟩ geometry.layout
      (bankFresh geometry G) (bankDisjoint geometry G) rfl geometry.layout.zeroLabel)
    ((prepareBank geometry G).execute environment Reference state) at source
  rw [preparedBank_zero] at source
  exact source

variable (capacity : Nat)

/-- Real retained readout allocation does not change any bank seed or reference block. -/
lemma allocateReadouts_seeded (environment : (geometry.model G).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext geometry G) Reference ((geometry.model G).HiddenState × History))
    (source : BasisSeeded.Holds (bankContext geometry G).quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (readoutContext geometry G capacity).quantumLayout.zeroLabel
      ((allocateReadouts geometry G capacity).execute environment Reference state) := by
  let bank := bankContext geometry G
  let amount := measurements geometry capacity
  let samples := samplesContext geometry G capacity
  let model := geometry.model G
  let allocate := MeasurementCells.allocate (model := model) bank 2 amount
  let scratch := Circuit.retain (model := model) samples (scratchKey geometry G capacity)
    (.finite 2) (scratchFresh geometry G capacity)
  have written := MeasurementCells.allocate_seeded (model := model) bank 2 amount
    environment bank.quantumLayout.zeroLabel state source
  rw [Reusable.cells_zero] at written
  have extended := BasisSeeded.retain environment samples.quantumLayout.zeroLabel
    (allocate.execute environment Reference state) written (scratchKey geometry G capacity)
    (.finite 2) (scratchFresh geometry G capacity)
  exact BasisSeeded.seq allocate scratch environment
    (readoutContext geometry G capacity).quantumLayout.zeroLabel state extended

/-- Both real prefix stages prepare one zero bank while retaining the same borrowed inputs. -/
lemma prepareReadouts_seeded (environment : (geometry.model G).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (inputContext geometry G) Reference ((geometry.model G).HiddenState × History)) :
    BasisSeeded.Holds (readoutContext geometry G capacity).quantumLayout.zeroLabel
      (((prepareBank geometry G).seq (allocateReadouts geometry G capacity)).execute
        environment Reference state) :=
  BasisSeeded.seq (prepareBank geometry G) (allocateReadouts geometry G capacity)
    environment (readoutContext geometry G capacity).quantumLayout.zeroLabel state
    (allocateReadouts_seeded geometry G capacity environment _
      (prepareBank_seeded geometry G environment state))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
