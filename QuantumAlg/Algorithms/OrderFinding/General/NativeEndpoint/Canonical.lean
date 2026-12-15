/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Execution.Minimum
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Execution.Minimum

public import QuantumAlg.Algorithms.OrderFinding.Oracle.Canonical
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Projections
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.GateCounts
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.ClassicalCounts
public import QuantumAlg.Util.Nat.ChooseTwo
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Specification
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.LiteralSyntax
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.LiteralSyntax
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Util.Order.Finding.Widths
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Algorithms.OrderFinding.Probability
import all QuantumAlg.Util.Order.Finding
import all QuantumAlg.Util.Classical.OrderRecovery

/-!
# General order finding on signed inputs and canonical register widths

The mathematical integer base is represented by its canonical residue in the
original borrowed input cell, alongside the supplied modulus. Both widths are fixed
by the modulus, so the source window and the complete resource bounds need no extra access premise.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint.Canonical

noncomputable section

/-- **Input.** An arbitrary integer base represented in its original canonical
borrowed cell, with its least positive modular order and modulus at least two.
The target and phase widths are respectively the ceilings of the binary
logarithms of the modulus and its square.

**Output.** The recovered modular order, or a reported unsuccessful sample.

**Resource budget.** Independent native event, quantum and classical storage,
and complete-execution depth budgets of the source sample and finite recovery.

**Success.** The true order is returned with probability at least
`Nat.totient r / (3 * r)`. The borrowed cells and their correlations are restored.

**Source.** [Sho95, source.tex:1124-1185]. -/
@[expose] public def problem {N : Nat} (modulus : 2 ≤ N) (x : Int) :
    Problem (.quantum AlgorithmGate.model
      (UnitarySource.model (Nat.clog 2 (N ^ 2) + Nat.clog 2 N) false false false)
      BitWord.model .empty) (SourceRuntimeEndpoint.inputContext (Nat.clog 2 N))
      (SourceRuntimeEndpoint.resultContext (Nat.clog 2 (N ^ 2)) (Nat.clog 2 N))
      (SourceRuntimeEndpoint.resultShape (Nat.clog 2 (N ^ 2))) :=
  let t := Nat.clog 2 (N ^ 2)
  let width := Nat.clog 2 N
  let spec : ClassicalAlgorithms.Modular.ModulusSpec width := modulusSpec modulus
  let x := (x : ZMod N).val
  { Witness := Nat
    valid := fun environment order state => orderAdmitted spec x t environment order state
    initialization := fun _ _ _ => True
    accepts := fun _ order _ output => output = .optionSome (CShape.wordOfNat (t + 1) order)
    successLB := fun _ order => SourceRuntimeEndpoint.successLB order
    states := fun _ _ => []
    resources :=
      { events := orderFindingEvents% t, width
        resident := SpacePool.ofCounts (kind := .quantum) [(.classicalBits,
          12 * t + 3 * width + 15 + Nat.max (t + 1) (8 * width + 2)),
          (.quantumSystems 2, t + width)]
        auxiliary := SpacePool.ofCounts (kind := .quantum) [(.classicalBits,
          12 * t + 2 * width + 15 + Nat.max (t + 1) (8 * width + 2)),
          (.quantumSystems 2, t + width)]
        codeSize := 22 * t * t + 122 * t + 44 * (t / 2) + 207 }
    quantumTimeLimit :=
      (if t + width = 0 then 0 else 1) +
        ((if t = 0 then 0 else 1) + 1 + (t + 5 * t.choose 2 + (if t / 2 = 0 then 0 else 3))) +
        t + 1 + (4 * (t + 1) + 4 + 2 * (t + 1) * (15 + 6 * (t + 1))) }

/-- The canonical-width execution satisfies the entire independent specification. -/
private lemma complete_correct {N : Nat} (modulus : 2 ≤ N) (x : Int) :
    Algorithm.Solves (algorithm modulus) (problem modulus x) :=
  SourceNativeEndpoint.algorithm_solves (modulusSpec modulus) (x : ZMod N).val (phaseWidth N)

/-- One canonical execution handles every admitted signed source and unknown order. -/
@[entrypoint] public theorem main {N : Nat} (x : Int) (modulus : 2 ≤ N) :
    ∃ candidate : Algorithm (.quantum AlgorithmGate.model
        (UnitarySource.model (Nat.clog 2 (N ^ 2) + Nat.clog 2 N) false false false)
        BitWord.model .empty) (SourceRuntimeEndpoint.inputContext (Nat.clog 2 N))
        (SourceRuntimeEndpoint.resultContext (Nat.clog 2 (N ^ 2)) (Nat.clog 2 N))
        (SourceRuntimeEndpoint.resultShape (Nat.clog 2 (N ^ 2))) true,
      Algorithm.Solves candidate (problem modulus x) :=
  ⟨algorithm modulus, complete_correct modulus x⟩

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint.Canonical
