/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term.TermElabM
meta import Lean.Elab.Term

public import QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
public import QuantumAlg.Algorithms.OrderFinding.Native
public import QuantumAlg.Core.Algorithm.ExecutionState
public import QuantumAlg.Util.Order.Finding
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Space
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Budget
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Execution.Input
import all QuantumAlg.Util.Nat.ChooseTwo

/-! # Literal capacities of the actual borrowed-input order finding program -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

open SourceRuntimeEndpoint (inputContext resultContext resultShape SourceInputs)

/-- The literal events of the actual sampler and complete finite recovery. -/
def orderLiteralEvents (t width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model (UnitarySource.model (t + width) false false false)
      BitWord.model .empty) :=
  let s : Nat := t + 1
  let w : Nat := width
  let m : ExecutionModel := .quantum AlgorithmGate.model
    (UnitarySource.model (t + w) false false false) BitWord.model .empty
  let one : Resource.Event m → Nat → ResourcePool m := @ResourcePool.singleton m
  let events : List (Resource.Event m) → ResourcePool m := @ResourcePool.ofList m
  let sample : ResourcePool m :=
    ResourcePool.scale (t + w) (one (.preparation (2 : ℕ+)) 1) +
      (ResourcePool.scale (2 * t + 3 * t.choose 2) (one (.gate .singleQubit) 1) +
        ResourcePool.scale (2 * t.choose 2 + 3 * (t / 2)) (one (.gate .cnot) 1) +
        one (.oracle UnitarySource.Coordinate.ordinary) 1) +
      (ResourcePool.scale t (one (.measurement (2 : ℕ+)) 1) +
        one (.classicalOperation (.nominalEncoding (.packFiniteBits t))) 1)
  let appendBit : ResourcePool m := one (.classicalOperation (.wordUnary .shiftLeft s)) 1 +
    one (.classicalOperation (.wordUnary .increment s)) 1
  let initialized : ResourcePool m := ResourcePool.scale s appendBit +
    (ResourcePool.scale s appendBit +
      events [.classicalOperation (.wordUnary .increment s),
        .classicalOperation (.wordUnary .increment w), .classicalOperation (.bit .not)])
  let multiply : ResourcePool m := one (.classicalOperation (.mulFull w w)) 1 +
    one (.classicalOperation (.divRem (w + w) (w + 1))) 1 +
    one (.classicalOperation (.wordResize (w + 1) w)) 1
  let power : ResourcePool m := one (.classicalOperation (.residueEncoding .unpack w)) 1 +
    (one (.classicalOperation (.wordUnary .copy (w + 1))) 1 +
      (one (.classicalOperation (.wordUnary .increment w)) 1 +
        (ResourcePool.scale s (multiply + multiply) +
          one (.classicalOperation (.wordUnary .copy w)) 1)))
  let rejected : ResourcePool m := events [.classicalOperation (.wordUnary .copy s),
    .classicalOperation (.wordUnary .copy s), .classicalOperation (.wordUnary .copy s),
    .classicalOperation (.wordUnary .copy s), .classicalOperation (.wordBinary .lessThan s)]
  let accepted : ResourcePool m := events [.classicalOperation (.wordUnary .copy s),
    .classicalOperation (.bit .copy), .classicalOperation (.bit .not)]
  let candidate : ResourcePool m := events [.classicalOperation (.divRem s s),
    .classicalOperation (.wordBinary .mulLow s), .classicalOperation (.wordBinary .add s)]
  let validation : ResourcePool m := events [.classicalOperation (.wordBinary .lessThan s),
    .classicalOperation (.wordBinary .equal w), .classicalOperation (.bit .and)]
  let visit : ResourcePool m := candidate + ((power + validation) +
    ResourcePool.max rejected accepted)
  sample + (initialized + (ResourcePool.scale (2 * s) visit +
    one (.classicalOperation (.nominalEncoding (.packOption s))) 1))

/-- The same caller-owned modulus and residue are present in all supported input blocks. -/
@[expose] public def orderAdmitted {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (x t : Nat) (environment : (Sampling.Native.Framed.model t width).Environment)
    (order : Nat) (state : ExecutionState (Execution.Store (inputContext width))
      (inputContext width).register) : Prop :=
  let access := SourceRuntimeEndpoint.sourceAccess spec x t
  ∃ actual : OrderFinding.Input spec.modulus x order,
    environment.quantum = OrderFinding.Native.interpretation access ∧
    SourceInputs actual access state ∧ 0 < t ∧ spec.modulus ^ 2 ≤ 2 ^ t ∧
      2 ^ t < 2 * spec.modulus ^ 2

open Lean Elab Term

private meta def inlineWidths (name : Name) (phase capacity : Syntax) : TermElabM Expr := do
  let phase ← elabTermEnsuringType phase (some (mkConst ``Nat))
  let capacity ← elabTermEnsuringType capacity (some (mkConst ``Nat))
  let .defnInfo definition ← withoutExporting (getConstInfo name)
    | throwError "expected a width-only literal definition"
  let .lam _ _ tail _ := definition.value
    | throwError "expected a phase width parameter"
  let .lam _ _ body _ := tail.instantiate1 phase
    | throwError "expected a capacity parameter"
  return body.instantiate1 capacity

/-- Insert the actual typed event pool for independent grammar checking. -/
elab "orderFindingEvents% " phase:term:max "," capacity:term:max : term =>
  inlineWidths ``orderLiteralEvents phase capacity


end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
