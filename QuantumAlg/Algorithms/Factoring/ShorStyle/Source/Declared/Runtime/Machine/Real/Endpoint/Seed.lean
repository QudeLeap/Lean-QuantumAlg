/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Seed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Zero.Reference

/-! # Physical zero of the same paid capacity-factoring endpoint -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (width : Nat)

private lemma ready_seeded (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History)) :
    BasisSeeded.Holds (bank base noQuantum width).quantumLayout.zeroLabel
      ((ready base noQuantum width).execute environment Reference state) := by
  let n := CapacityZero.geometryIndex width
  have transfer (k : Nat) (same : modulusBits n = k)
      (env : (CapacityQuery.model k).Environment)
      (incoming : State base Reference ((CapacityQuery.model k).HiddenState × History)) :
      BasisSeeded.Holds (bank base noQuantum width).quantumLayout.zeroLabel
        ((readyAt base noQuantum n k same).execute env Reference incoming) := by
    subst k
    exact Initialized.ready_seeded base noQuantum n (environment := env) incoming
  exact transfer width (CapacityZero.geometry_width width) environment state

/-- Every path of this actual initializer and retry loop finishes with its whole bank in zero. -/
lemma runAtCount_seeded (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History)) :
    BasisSeeded.Holds (post base noQuantum width count).quantumLayout.zeroLabel
      ((runAtCount base noQuantum width positive modulus count).code.execute
        environment Reference state) := by
  cases count with
  | zero => exact CapacityZero.run_seeded base noQuantum width positive environment state
  | succ count =>
      let initial := ready base noQuantum width
      let placed := liftInput base noQuantum width modulus
      let references := refs base noQuantum width
      let wires := bankWires base noQuantum width
      let loop := CapacityLoop.code placed references wires (count + 1)
      exact BasisSeeded.seq (environment := environment) initial loop _ state
        (CapacityLoop.code_seeded (environment := environment) placed references wires (count + 1)
          (initial.execute environment Reference state)
          (ready_seeded base noQuantum width environment state))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
