/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Blocks.Execution

/-! # Compare full measured query executions on arbitrary external reference systems -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {extra lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

attribute [local instance] Classical.decEq
attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment) (reference : Register)
  {History : Type} [Fintype History]
  (state : State ctx reference (services.HiddenState × History))


/-- The physical replacement preserves the entire Store and external reference at each outcome. -/
lemma readout_eq_original (onto : Function.Surjective encoding.encode) :
    ((query p bank wires roles different results separate body).execute
      environment reference state).mapClassical
        (fun label => (label.1, (label.2.1, (label.2.2.1,
          outcome (services := services) p bank wires roles different results separate
            body label.2.2.2)))) =
      originalScopedReadoutExecution p bank wires roles different results separate
        body environment reference state onto :=
  tail_readout_eq_original p bank wires roles different results separate
    (restore p bank wires roles different) onto body environment
    (restoreLaw p bank wires roles different onto environment)
    (WordPhase.instrument_store p.frame p.physical p.sameWires (lowTarget p bank wires)
      (ExistingBits.cells _ p.parity roles)
      (ExistingBits.cells_distinct _ p.parity roles different)
      (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source)
      onto (target_match p bank wires) environment)
    (fun _ => rfl) reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
