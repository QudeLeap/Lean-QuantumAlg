/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Transition
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Original
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write

/-! # Exact caller-store agreement and reuse of the same divisors and measured mask -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers

open Execution ClassicalWorkspace

noncomputable section

variable {extra : Nat} {ctx outer : RuntimeCtx .quantum} (regs : Registers extra ctx)

private lemma save_write (temporary : CWriteRef ctx .bit) (store : Store ctx) :
    store.applyOp (regs.saveOp temporary) =
      store.write temporary (.bit ((store.read regs.current).toNat.testBit (extra + 2))) := by
  unfold Store.applyOp
  apply congrArg (store.write temporary)
  apply eq_bit
  exact wordBit_read regs.current (Fin.last (extra + 2)) store

private lemma output_write (parity temporary : CWriteRef ctx .bit) (store : Store ctx) :
    let x := (store.read regs.current).toNat
    (store.applyOp (regs.outputOp parity temporary)) =
      store.write parity (.bit (if parity.key = temporary.key then false
        else x.testBit 0 ^^ x.testBit (2 ^ rounds (extra + 3)))) := by
  intro x
  unfold Store.applyOp
  apply congrArg (store.write parity)
  apply eq_bit
  have xorBit (left right : CShape.Value .bit) :
      (Resource.BitOpcode.eval .xor (.product left right)).toBool =
        (left.toBool ^^ right.toBool) := by
    cases left
    cases right
    rfl
  change (Resource.BitOpcode.eval .xor (.product (store.read (wordBit regs.current 0))
    (store.read (wordBit regs.current
      (if parity.key = temporary.key then 0 else midpoint extra))))).toBool = _
  by_cases same : parity.key = temporary.key
  · rw [ite_eq_left same, ite_eq_left same, xorBit, Bool.xor_self]
  · rw [ite_eq_right same, ite_eq_right same, xorBit, wordBit_read, wordBit_read]
    rfl

/-- Every caller read is outside the two active arithmetic registers. -/
structure Fresh (lift : Transport outer ctx) : Prop where
  mask : regs.Outside regs.mask
  caller : ∀ {shape : CShape} (input : CInputRef outer shape), regs.Outside (lift.liftInput input)

/-- Reusable invariant before and after every addressed table entry. -/
structure Agreement (lift : Transport outer ctx) (measured : CInputRef outer (.bits (extra + 3)))
    (caller : Store outer) (store : Store ctx) : Prop where
  reads : lift.ReadsAs caller store
  decoded : (store.read regs.mask).toNat = maskValue measured caller
  ready : regs.Ready store

variable {regs} {lift : Transport outer ctx} {measured : CInputRef outer (.bits (extra + 3))}
  {caller : Store outer} {store : Store ctx}

private lemma Agreement.update (agree : regs.Agreement lift measured caller store)
    (output : CWriteRef outer .bit) (bit : CShape.Value .bit) :
    regs.Agreement lift measured (caller.write output bit)
      (store.write (lift.liftWrite output) bit) := by
  refine ⟨lift.workspaceTransport_readsAs_write agree.reads output bit, ?_,
    agree.ready.distinct, agree.ready.outside, ?_⟩
  · rw [read_word_write_bit, agree.decoded]
    unfold maskValue
    apply congrArg Nat.ofBits
    funext index
    exact congrArg (fun v => (v.bitGet index).toBool)
      (read_mask_write_bit caller output bit measured).symm
  · intro index
    rw [read_word_write_bit, agree.ready.divisorValue]

private lemma Agreement.result (agree : regs.Agreement lift measured caller store)
    (fresh : regs.Fresh lift) {after : Store ctx} {x : Nat}
    (result : regs.Result store after x) :
    regs.Agreement lift measured caller after := by
  refine ⟨fun input => (result.frame _ (fresh.caller input)).trans (agree.reads input), ?_,
    agree.ready.distinct, agree.ready.outside, ?_⟩
  · rw [result.frame _ fresh.mask, agree.decoded]
  · intro index
    rw [result.frame _ (agree.ready.outside index), agree.ready.divisorValue]

/-- The word implementation updates exactly the caller cells of the old pair traversal.
No output separation or restriction on the structure of the source references is needed. -/
lemma Agreement.program {oracles : OracleModel} {services : ClassicalOracleModel}
    (agree : regs.Agreement lift measured caller store) (fresh : regs.Fresh lift)
    (table : CInputRef outer (.unsignedWord (extra + 3)))
    (parity temporary : CWriteRef outer .bit) :
    regs.Agreement lift measured (storeStep parity temporary (inputs table measured) caller)
      ((regs.program (oracles := oracles) (services := services) (lift.liftInput table)
        (lift.liftWrite parity) (lift.liftWrite temporary)).record store).1 := by
  have reduced := foldedStore_result (oracles := oracles) (services := services)
    agree.ready (lift.liftInput table)
  have complete := agree.result fresh reduced
  have read := reduced.read
  rw [agree.reads, agree.decoded] at read
  have bounded : ((caller.read table).toNat &&& maskValue measured caller) < 2 ^ (extra + 3) :=
    Nat.lt_of_le_of_lt Nat.and_le_left (caller.read table).toNat_lt
  have top := foldWord_top bounded (rounds (extra + 3))
  rw [show extra + 3 - 1 = extra + 2 by omega] at top
  rw [program_store, output_write, save_write, read_word_write_bit, read, top,
    foldWord_value, lift.liftWrite_key, lift.liftWrite_key, original_store]
  exact (complete.update temporary _).update parity _

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers
