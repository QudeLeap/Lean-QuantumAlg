/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.LayerAlignment
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Allocated
import all QuantumAlg.Util.FinPow.BinaryBasis

/-! # Every fixed selector reads its real resident flag in the original Store -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {ctx : RuntimeCtx .quantum}

private def storeFlags (store : Store ctx) (key : StorageKey) : Bool :=
  if found : ∃ ref : CStorageRef ctx .bit, ref.key = key then
    (store.read (.storage found.choose)).toBool
  else false

private lemma storeFlags_reads (store : Store ctx) :
    KeyedFlags store (storeFlags store) := by
  intro ref
  have found : ∃ cell : CStorageRef ctx .bit, cell.key = ref.key := ⟨ref, rfl⟩
  unfold storeFlags
  rw [dite_eq_left found]
  rw [CStorageRef.storageRef_eq_of_key found.choose ref found.choose_spec]

variable {width : Nat} (placement : OwnedTarget ctx width)
  (cells : Cells ctx (copyShapes width)) (store : Store ctx)

private def originalFlag (index : Fin width) : Bool :=
  (store.read (.storage (workspaceBit cells index).toCStorageRef)).toBool

/-- Reading a nominal bit key after the actual owned view uses the same incoming value. -/
lemma allocatedFlag_reads (index : Fin width) :
    storeFlags (placement.sliceView.store store) (allocatedLeaf placement cells index).inputKey =
      originalFlag cells store index := by
  let actual := (workspaceBit cells index).toCStorageRef
  let viewed := placement.sliceView.storage actual
  have selected := (storeFlags_reads (placement.sliceView.store store) viewed).symm
  have kept := placement.sliceView.store_read store actual
  exact selected.trans (congrArg CShape.Value.toBool kept)

/-- The stored mask is assembled solely from the values already resident in the actual code. -/
def savedWord : Fin (2 ^ width) :=
  ⟨Nat.ofBits (originalFlag cells store), Nat.ofBits_lt_two_pow _⟩

lemma savedWord_testBit (index : Fin width) :
    (savedWord cells store).val.testBit index.val = originalFlag cells store index :=
  Nat.testBit_ofBits_lt _ index.val index.isLt

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
