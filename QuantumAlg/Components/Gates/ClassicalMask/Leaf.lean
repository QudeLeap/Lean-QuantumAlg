/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context.LayoutView.Atomization
import all QuantumAlg.Core.Base.Accounting.Context.LayoutView.Atomization

public import QuantumAlg.Components.Gates.ClassicalMask.Parallel
public import QuantumAlg.Components.Gates.ClassicalMask.Selector.Form
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Form
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# One actual stored operand and owned-qubit correction leaf

The context contains exactly one original typed classical cell and one original
owned physical wire. The two stored arms are provided by the existing mask
tree. This descriptor has no input value, program callback or semantic axiom.
-/

namespace QuantumAlg.Gate.ClassicalMask

/-- The two disjoint real entries consumed by one fixed correction leaf. -/
public structure Leaf where
  /-- The actual classical operand key. -/
  inputKey : StorageKey
  /-- The existing strict view's grouping key for this original physical wire. -/
  wireKey : StorageKey
  /-- The original physical identity and dimension. -/
  wire : QuantumWire
  /-- The selected physical system is a qubit. -/
  qubit : wire.dimension = 2
  /-- The original stored operand representation. -/
  form : Selector.Form := .bit
  /-- The original classical ownership role, without reclassification. -/
  inputRole : StorageRole := .workspace
  /-- The original role of the selected physical system. -/
  wireRole : QuantumEntryRole := .ownedLayout
  /-- The classical operand and quantum grouping marker have different actual keys. -/
  separate : inputKey ≠ wireKey

namespace Leaf

/-- The complete local entry list, with both original ownership roles fixed. -/
public def entries (leaf : Leaf) : List (RuntimeEntry .quantum) :=
  [.storage leaf.inputKey leaf.inputRole leaf.form.shape,
    QuantumLayoutView.single leaf.wireRole leaf.wireKey leaf.wire]

/-- Both entries retain their original keys, independent of their ownership roles. -/
public lemma entry_keys (leaf : Leaf) :
    leaf.entries.map RuntimeEntry.key = [leaf.inputKey, leaf.wireKey] := by
  change [leaf.inputKey, (QuantumLayoutView.single leaf.wireRole leaf.wireKey leaf.wire).key] = _
  rw [QuantumLayoutView.single_key]

private lemma entry_wires (leaf : Leaf) :
    leaf.entries.flatMap RuntimeEntry.quantumWires = [leaf.wire] := by
  simp only [entries, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change ([] : List QuantumWire) ++
    (QuantumLayoutView.single leaf.wireRole leaf.wireKey leaf.wire).quantumWires = [leaf.wire]
  rw [List.nil_append, QuantumLayoutView.single_wires]

/-- A literal two-entry local context, with one real physical wire. -/
public def context (leaf : Leaf) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries leaf.entries
    (by
      rw [entry_keys]
      exact List.nodup_cons.mpr
        ⟨fun same => leaf.separate (List.mem_singleton.mp same), List.nodup_singleton _⟩)
    (by
      rw [entry_wires]
      exact List.nodup_singleton _)

/-- The local operand retains the complete original classical entry. -/
public def input (leaf : Leaf) : CInputRef leaf.context leaf.form.shape :=
  .storage ⟨leaf.inputKey, leaf.inputRole, .here⟩

/-- The sole actual physical position of this local context. -/
public def wirePosition (leaf : Leaf) : Fin leaf.context.systemCount :=
  ⟨0, by
    change 0 < (leaf.entries.flatMap RuntimeEntry.quantumWires).length
    rw [entry_wires, List.length_singleton]
    exact Nat.zero_lt_one⟩

/-- The local layout uses the original wire independently of its inherited role. -/
public lemma wirePosition_wire (leaf : Leaf) :
    leaf.context.quantumLayout.wire leaf.wirePosition = leaf.wire := by
  have onlyWire : leaf.context.quantumWires = [leaf.wire] := entry_wires leaf
  have member : leaf.context.quantumLayout.wire leaf.wirePosition ∈
      leaf.context.quantumLayout.wires := by
    exact List.mem_ofFn.mpr ⟨leaf.wirePosition, rfl⟩
  rw [RuntimeCtx.quantumLayout_wires, onlyWire, List.mem_singleton] at member
  exact member

private lemma maskLeaf_wire_dimension (leaf : Leaf) :
    (leaf.context.quantumLayout.wire leaf.wirePosition).dimension = 2 :=
  (congrArg QuantumWire.dimension (wirePosition_wire leaf)).trans leaf.qubit

/-- The existing fixed X/identity leaf on the original operand and physical qubit. -/
public def tree (leaf : Leaf) : Tree leaf.context :=
  .leaf (leaf.form.select leaf.input) leaf.wirePosition (maskLeaf_wire_dimension leaf)

/-- Every paired entry contributes one correction leaf, independently of its stored bit value. -/
public lemma maskLeaf_tree_width (leaf : Leaf) : leaf.tree.width = 1 := by rfl

end Leaf

end QuantumAlg.Gate.ClassicalMask
