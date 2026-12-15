/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Parallel.Size
import all QuantumAlg.Components.Encoded.BitGates.Controlled.Fredkin.Parallel.Resources
import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Barrel.Parallel.Program
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static syntax of the actual parallel controlled permutations -/

namespace QuantumAlg.EncodedBit

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

private lemma pair_size (frame : FredkinParallel.Frame encoding)
    (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (frame.program physical oracles).size + 1 =
      3 * (frame.program physical oracles).eventCost.card := by
  have layer : (frame.cnotLayer.program physical oracles).size = 6 := by
    unfold WindowLookup.CnotLayer.program GateSpec.parallelProgramList
    rw [UnitaryCircuit.nativeLayer_size, List.length_map]
    rfl
  have size : (frame.program physical oracles).size = 17 := by
    have first : (frame.firstToffoli.program physical oracles).size = 1 := rfl
    have second : (frame.secondToffoli.program physical oracles).size = 1 := rfl
    simp only [FredkinParallel.Frame.program, UnitaryCircuit.unitaryCircuit_seq_size,
      layer, first, second]
  rw [size, ← UnitaryCircuit.ofList_eventTrace_eq_eventCost, frame.program_eventTrace]
  rfl

private lemma permutation_size {size : Nat} (frame : PermutationParallel.Frame encoding size)
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (exchanges : List (Permutation.Transposition (Fin size))) :
    (frame.program physical oracles exchanges).size =
      3 * (frame.program physical oracles exchanges).eventCost.card + 1 := by
  induction exchanges with
  | nil => rfl
  | cons exchange rest ih =>
      have head := pair_size (frame.exchangeFrame exchange) physical oracles
      simp only [PermutationParallel.Frame.program, UnitaryCircuit.unitaryCircuit_seq_size,
        UnitaryCircuit.seq_eventCost, Multiset.card_add, ih]
      omega

/-- Each actual exchange stores both parallel CNOT layers and the two common-control gates. -/
lemma PermutationBarrelParallel.Frame.program_size {size controls : Nat}
    (frame : PermutationBarrelParallel.Frame encoding size controls)
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (permutation : Equiv.Perm (Fin size)) (stages : List (Fin controls × Nat)) :
    (frame.program physical oracles permutation stages).size =
      3 * (frame.program physical oracles permutation stages).eventCost.card +
        2 * stages.length + 1 := by
  induction stages with
  | nil => rfl
  | cons stage rest ih =>
      have head := permutation_size (frame.pairFrame stage.1) physical oracles
        (Permutation.transpositions (permutation ^ stage.2))
      change (frame.stageProgram physical oracles permutation stage).size =
        3 * (frame.stageProgram physical oracles permutation stage).eventCost.card + 1 at head
      simp only [PermutationBarrelParallel.Frame.program, UnitaryCircuit.unitaryCircuit_seq_size,
        UnitaryCircuit.seq_eventCost, Multiset.card_add, ih, head, List.length_cons]
      omega

end

end QuantumAlg.EncodedBit
