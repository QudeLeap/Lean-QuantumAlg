/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Domain

/-!
# Distribution of the actual terminal option instruction

The paid encoder reads the two persistent cells and writes their measured
optional result to the actual public result cell.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual final option instruction writes the logical read of the same persistent latches. -/
lemma code_outputPMF {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) (count : Nat)
    (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) :
    let rounds := body count modulus refs wires
    let actual := code modulus refs wires count
    let final := finalFeedback count refs
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun item => item.1.read (FirstAccepted.cellRead final.result)) =
      ((rounds.execute environment Reference state).toPMF
        ((rounds.execute_mass environment Reference state).trans normalized)).map
          (fun item => selectorValue final item.1) := by
  let rounds := body count modulus refs wires
  let entered := rounds.execute environment Reference state
  let enteredNorm := (rounds.execute_mass environment Reference state).trans normalized
  let final := finalFeedback count refs
  let action := ClassicalOp.packOption (context ctx width count) (selectorInput final) final.result
  let packed := BitWord.instruction (execution := CapacityQuery.model width) action
  let completed := packed.execute environment Reference entered
  let completedNorm := (packed.execute_mass environment Reference entered).trans enteredNorm
  let actual := code modulus refs wires count
  let after := actual.execute environment Reference state
  let afterNorm := (actual.execute_mass environment Reference state).trans normalized
  have sequence := Circuit.execute_seq (environment := environment) rounds packed state
  let read (store : Store (context ctx width count)) :=
    store.read (FirstAccepted.cellRead final.result)
  refine (mapped_readout completed after _ sequence completedNorm afterNorm
    (fun item => read item.1)).trans ?_
  have interpreted := BitWord.bitWord_instruction_execute (execution := CapacityQuery.model width)
    action environment entered
  refine (mapped_readout entered completed _ interpreted enteredNorm completedNorm
    (fun item => read item.1)).trans ?_
  apply congrArg (fun observe => (entered.toPMF enteredNorm).map observe)
  funext entry
  exact Store.read_applyOp_output entry.1 action

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
