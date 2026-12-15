/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Allocated
import all QuantumAlg.Components.Gates.ClassicalMask.Paid.Semantics

/-!
# Complete execution of the seed's actual four-cell workspace

The original stored modulus selects the full native mask. The same program
allocates, writes and releases all four classical cells. Its path contains
those actual writes and corrections, while the original Store, hidden state,
history, reference correlations and subnormalized mass remain intact.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalWorkspace Gate.ClassicalMask

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}

/-- The complete physical mask selected by the original stored operand, including small values. -/
def storedOperator (w : Nat) (bank : OwnedBank ctx)
    (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (input : CInputRef ctx (.unsignedWord (w + 1)))
    (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (bank.wordTarget physical sameBank
    (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
    (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))).nativeMaskOperator
      environment (fun index =>
        if index.val < 3 then (store.read input).toNat.testBit index.val else true)

/-- The real lexical workspace restores every original Store and retains its entire path. -/
lemma code_execute (w : Nat) (bank : OwnedBank ctx)
    (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (input : CInputRef ctx (.unsignedWord (w + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    ∃ path : Store ctx → (code (services := services) w bank physical sameBank input).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (code (services := services) w bank physical sameBank input).execute
          environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            (storedOperator w bank physical sameBank input environment.quantum entry.1)
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              (entry.1, (entry.2.1, (entry.2.2, path entry.1))) := by
  let target := bank.wordTarget physical sameBank
    (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
    (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
  let originalOperator := storedOperator w bank physical sameBank input environment.quantum
  obtain ⟨record, actualOperator, equation, preserves, agrees⟩ :=
    withCellsWithQuantumWiresFrom_hasExactUnitaryRecord environment originalOperator
      (Transport.id ctx) rfl (copyShapes 4)
      (fun cells distinct transport _ _ extension =>
        body (services := services) w (transport.liftInput input)
          (target.underPrefix extension) cells distinct)
      (by
        intro inner cells distinct transport separated innerSame extension
        let copies := loadBitsRecord
          (model := .quantum AlgorithmGate.model .empty BitWord.model services)
          w (transport.liftInput input) (workspaceBit cells)
        refine ⟨(fun store =>
          let copied := copies store
          (copied.1, (copied.2, allocatedSelectedPath (target.underPrefix extension)
            cells distinct .empty BitWord.model services copied.1))),
          (fun store => allocatedSelectedOperator (target.underPrefix extension)
            cells distinct environment.quantum (copies store).1), ?_, ?_, ?_⟩
        · intro reference history _ state
          exact (body_execute (services := services) w (transport.liftInput input)
            (target.underPrefix extension) cells distinct environment reference state).trans
              (ExecutionState.executionState_mapClassical_congr _ rfl)
        · intro caller store reads
          exact (allocatedLoadBits_readsAs (services := services)
            w input cells distinct transport separated caller store reads).2
        · intro caller store reads
          have loaded := (allocatedLoadBits_readsAs (services := services)
            w input cells distinct transport separated caller store reads).1
          have sameMask :
              (fun index => ((copies store).1.read
                (.storage (workspaceBit cells index).toCStorageRef)).toBool) =
              (fun index =>
                if index.val < 3 then (caller.read input).toNat.testBit index.val else true) := by
            funext index
            exact loaded index
          have selected := allocatedSelectedOperator_eq_nativeMaskOperator
            (target.underPrefix extension) cells distinct environment.quantum (copies store).1
          have native := congrArg
            ((target.underPrefix extension).nativeMaskOperator environment.quantum) sameMask
          exact selected.trans (native.trans
            (nativeMaskOperator_underPrefix target extension innerSame environment.quantum _)))
  have operators : actualOperator = originalOperator := by
    funext store
    exact agrees store store (Transport.workspaceTransport_readsAs_id store)
  refine ⟨fun store => (record store).2, ?_⟩
  intro Reference History _ state
  change (withCellsWithQuantumWiresFrom
    (model := .quantum AlgorithmGate.model .empty BitWord.model services)
    (Transport.id ctx) rfl (copyShapes 4)
    (fun cells distinct transport _ _ extension =>
      body (services := services) w (transport.liftInput input)
        (target.underPrefix extension) cells distinct)).execute environment Reference state = _
  rw [equation, operators]
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  have restored : (record entry.1).1 = entry.1 :=
    Transport.workspaceTransport_readsAs_id_iff.mp
      (preserves entry.1 entry.1 (Transport.workspaceTransport_readsAs_id entry.1))
  exact congrArg (fun store : Store ctx =>
    (store, (entry.2.1, (entry.2.2, (record entry.1).2)))) restored

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
